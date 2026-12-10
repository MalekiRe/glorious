// A web server's access log analysed: 300,000 generated lines in the
// Combined Log Format (55 MB) are parsed field by field, each request's
// path normalised to its route (`/api/v1/users/:id`), and the requests
// summed by route, client, status, hour and browser; then a report: the
// busiest routes and clients, the routes with the most errors, and the
// response sizes' percentiles.
use std::collections::HashMap;
use std::fmt::Write;

struct Rng {
    state: i64,
}
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
    fn below(&mut self, n: i64) -> i64 {
        self.next() % n
    }
}

// ---- The log.

fn generate(rng: &mut Rng, lines: i64) -> String {
    let months = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
    let methods = ["GET", "GET", "GET", "POST", "GET", "PUT", "GET", "DELETE"];
    let agents = [
        "Mozilla/5.0 (X11; Linux x86_64; rv:119.0) Gecko/20100101 Firefox/119.0",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/119.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_1) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.1 Safari/605.1.15",
        "curl/8.4.0",
        "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.1 Mobile/15E148 Safari/604.1",
    ];
    let mut out = String::new();
    for i in 0..lines {
        // Clients: a few busy ones, many quiet.
        let a = rng.below(5000);
        let host = if rng.below(4) == 0 { a % 50 } else { a };
        write!(out, "10.{}.{}.{}", host / 256 % 256, host % 256, (host * 7) % 256).unwrap();
        out.push_str(if host % 3 == 0 { " - alice [" } else { " - - [" });
        let second = i * 86400 / lines;
        write!(out, "{:02}/{}/2023:{:02}:{:02}:{:02} +0000] \"", 1 + i * 28 / lines, months[(i * 12 / lines) as usize % 12],
            second / 3600, second / 60 % 60, second % 60).unwrap();
        out.push_str(methods[rng.below(8) as usize]);
        out.push(' ');
        let id = rng.below(20000);
        let kind = rng.below(20);
        match kind {
            0..=5 => write!(out, "/api/v1/users/{}", id).unwrap(),
            6..=8 => write!(out, "/api/v1/users/{}/orders?page={}", id, rng.below(5)).unwrap(),
            9..=11 => write!(out, "/products/{}?ref=home", id % 3000).unwrap(),
            12..=13 => write!(out, "/search?q=term{}", id % 100).unwrap(),
            14..=15 => out.push_str(if id % 2 == 0 { "/static/css/site.css" } else { "/static/img/logo.png" }),
            16 => write!(out, "/admin/reports/{}/{}", 2020 + id % 4, 1 + id % 12).unwrap(),
            17 => out.push_str("/login"),
            _ => out.push('/'),
        }
        out.push_str(" HTTP/1.1\" ");
        let status = match rng.below(100) {
            0..=79 => 200,
            80..=87 => 304,
            88..=94 => 404,
            95..=97 => 301,
            _ => 500,
        };
        let bytes = if status == 304 { 0 } else { 200 + rng.below(50000) };
        write!(out, "{} {}", status, bytes).unwrap();
        out.push_str(if rng.below(3) == 0 { " \"-\" \"" } else { " \"https://shop.example.com/products?from=email\" \"" });
        out.push_str(agents[rng.below(6) as usize]);
        out.push_str("\"\n");
        // Now and then a line cut short.
        if i % 997 == 0 {
            out.push_str("10.0.0.1 - - [01/Jan/2023:00:00:00 +0000] \"GET /broken\n");
        }
    }
    out
}

// ---- One line.

struct Entry<'a> {
    ip: &'a str,
    hour: i64,
    method: &'a str,
    path: &'a str,
    status: i64,
    bytes: i64,
    agent: &'a str,
}

fn parse_line(line: &str) -> Option<Entry<'_>> {
    let (ip, rest) = line.split_once(' ')?;
    let (_, rest) = rest.split_once(" [")?;
    let (time, rest) = rest.split_once("] \"")?;
    let (request, rest) = rest.split_once("\" ")?;
    let (status, rest) = rest.split_once(' ')?;
    let (bytes, rest) = rest.split_once(" \"")?;
    let (_, agent) = rest.split_once("\" \"")?;
    let agent = agent.strip_suffix('"')?;
    let parts: Vec<&str> = request.split(' ').collect();
    if parts.len() != 3 || time.len() < 14 {
        return None;
    }
    Some(Entry {
        ip,
        hour: time[12..14].parse().ok()?,
        method: parts[0],
        path: parts[1],
        status: status.parse().ok()?,
        bytes: bytes.parse().ok()?,
        agent,
    })
}

// The path without its query, numbers in it replaced by `:id`, after the
// method.
fn route(method: &str, path: &str) -> String {
    let bare = path.split_once('?').map_or(path, |(p, _)| p);
    let mut out = String::from(method);
    out.push(' ');
    let mut segments = bare.split('/');
    segments.next();
    let mut any = false;
    for s in segments {
        any = true;
        out.push('/');
        out.push_str(if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) { ":id" } else { s });
    }
    if !any {
        out.push('/');
    }
    out
}

fn browser(agent: &str) -> usize {
    if agent.contains("bot") {
        4
    } else if agent.starts_with("curl") {
        3
    } else if agent.contains("Firefox") {
        0
    } else if agent.contains("Chrome") {
        1
    } else if agent.contains("Safari") {
        2
    } else {
        5
    }
}

struct Route {
    count: i64,
    bytes: i64,
    errors: i64,
}

fn per_mille(part: i64, whole: i64) -> String {
    let p = part * 1000 / whole;
    format!("{}.{}%", p / 10, p % 10)
}

fn main() {
    let mut rng = Rng { state: 42 };
    let text = generate(&mut rng, 300000);
    println!("{}", text.len());

    let mut routes: HashMap<String, Route> = HashMap::new();
    let mut clients: HashMap<&str, i64> = HashMap::new();
    let mut statuses = [0i64; 6];
    let mut hours = [0i64; 24];
    let mut browsers = [0i64; 6];
    let mut sizes = Vec::new();
    let mut bad = 0;
    let mut total = 0;
    for line in text.lines() {
        match parse_line(line) {
            Some(e) => {
                total += 1;
                let r = routes.entry(route(e.method, e.path)).or_insert(Route { count: 0, bytes: 0, errors: 0 });
                r.count += 1;
                r.bytes += e.bytes;
                if e.status >= 500 {
                    r.errors += 1;
                }
                *clients.entry(e.ip).or_insert(0) += 1;
                statuses[(e.status / 100) as usize] += 1;
                hours[e.hour as usize] += 1;
                browsers[browser(e.agent)] += 1;
                if e.status != 304 {
                    sizes.push(e.bytes);
                }
            }
            None => bad += 1,
        }
    }
    println!("requests {}, bad lines {}, routes {}, clients {}", total, bad, routes.len(), clients.len());

    let mut ranked: Vec<(String, Route)> = routes.into_iter().collect();
    ranked.sort_by(|a, b| b.1.count.cmp(&a.1.count).then_with(|| a.0.cmp(&b.0)));
    for (name, r) in &ranked[..10] {
        println!("{}: {} requests, {} bytes each", name, r.count, r.bytes / r.count);
    }
    ranked.sort_by(|a, b| b.1.errors.cmp(&a.1.errors).then_with(|| a.0.cmp(&b.0)));
    for (name, r) in &ranked[..3] {
        println!("errors: {} {} of {}", name, r.errors, r.count);
    }

    let mut busiest: Vec<(&str, i64)> = clients.into_iter().collect();
    busiest.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
    for (ip, n) in &busiest[..5] {
        println!("{} {}", ip, n);
    }

    let mut line = String::from("status");
    for k in 1..6 {
        write!(line, " {}xx {}", k, per_mille(statuses[k], total)).unwrap();
    }
    println!("{}", line);
    let mut peak = 0;
    for k in 1..24 {
        if hours[k] > hours[peak] {
            peak = k;
        }
    }
    println!("peak hour {} with {}", peak, hours[peak]);
    let names = ["firefox", "chrome", "safari", "curl", "bot", "other"];
    let mut shares = String::from("browsers");
    for k in 0..6 {
        write!(shares, " {} {}", names[k], per_mille(browsers[k], total)).unwrap();
    }
    println!("{}", shares);
    sizes.sort();
    let n = sizes.len();
    println!("bytes p50 {} p90 {} p99 {} max {}", sizes[n * 50 / 100], sizes[n * 90 / 100], sizes[n * 99 / 100], sizes[n - 1]);
    println!("{}", total);
}
