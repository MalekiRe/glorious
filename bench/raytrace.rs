// A small ray tracer: spheres on a floor, a point light with shadows and
// reflections, rendered with four samples a pixel to an RGB buffer; a
// checksum of the buffer.
use std::ops::{Add, Mul, Sub};

#[derive(Clone, Copy)]
struct Vec3 { x: f64, y: f64, z: f64 }

fn vec3(x: f64, y: f64, z: f64) -> Vec3 { Vec3 { x, y, z } }

impl Add for Vec3 { type Output = Vec3; fn add(self, b: Vec3) -> Vec3 { vec3(self.x + b.x, self.y + b.y, self.z + b.z) } }
impl Sub for Vec3 { type Output = Vec3; fn sub(self, b: Vec3) -> Vec3 { vec3(self.x - b.x, self.y - b.y, self.z - b.z) } }
impl Mul<f64> for Vec3 { type Output = Vec3; fn mul(self, t: f64) -> Vec3 { vec3(self.x * t, self.y * t, self.z * t) } }

impl Vec3 {
    fn times(self, b: Vec3) -> Vec3 { vec3(self.x * b.x, self.y * b.y, self.z * b.z) }
    fn dot(self, b: Vec3) -> f64 { self.x * b.x + self.y * b.y + self.z * b.z }
    fn length(self) -> f64 { self.dot(self).sqrt() }
    fn normalized(self) -> Vec3 { self * (1.0 / self.length()) }
}

struct Ray { origin: Vec3, dir: Vec3 }

struct Sphere { center: Vec3, radius: f64, color: Vec3, reflect: f64 }

impl Sphere {
    // How far along the ray it is first met, if it is.
    fn hit(&self, ray: &Ray) -> Option<f64> {
        let oc = ray.origin - self.center;
        let b = oc.dot(ray.dir);
        let c = oc.dot(oc) - self.radius * self.radius;
        let disc = b * b - c;
        if disc < 0.0 { return None; }
        let root = disc.sqrt();
        let near = -b - root;
        if near > 0.0001 { return Some(near); }
        let far = -b + root;
        if far > 0.0001 { Some(far) } else { None }
    }
}

struct Scene { spheres: Vec<Sphere>, light: Vec3 }

// The nearest sphere the ray meets, and how far.
fn nearest(scene: &Scene, ray: &Ray) -> Option<(usize, f64)> {
    let mut best: Option<(usize, f64)> = None;
    for (i, s) in scene.spheres.iter().enumerate() {
        if let Some(t) = s.hit(ray) {
            match best {
                Some((_, bt)) if t >= bt => {}
                _ => best = Some((i, t)),
            }
        }
    }
    best
}

fn trace(scene: &Scene, ray: Ray, depth: i64) -> Vec3 {
    match nearest(scene, &ray) {
        None => {
            // The sky: lighter towards the top.
            let t = 0.5 * (ray.dir.y + 1.0);
            vec3(1.0, 1.0, 1.0) * (1.0 - t) + vec3(0.5, 0.7, 1.0) * t
        }
        Some((i, t)) => {
            let s = &scene.spheres[i];
            let point = ray.origin + ray.dir * t;
            let normal = (point - s.center).normalized();
            let to_light = scene.light - point;
            let light_dir = to_light.normalized();
            let shadow = Ray { origin: point, dir: light_dir };
            let lit = match nearest(scene, &shadow) { Some((_, st)) => st > to_light.length(), None => true };
            let diffuse = if lit { normal.dot(light_dir).max(0.0) } else { 0.0 };
            let local = s.color * (0.1 + 0.9 * diffuse);
            if depth < 3 && s.reflect > 0.0 {
                let bounce = ray.dir - normal * (2.0 * ray.dir.dot(normal));
                let seen = trace(scene, Ray { origin: point, dir: bounce }, depth + 1);
                local * (1.0 - s.reflect) + seen.times(s.color) * s.reflect
            } else {
                local
            }
        }
    }
}

fn channel(x: f64) -> u8 { (x.clamp(0.0, 1.0) * 255.0 + 0.5) as u8 }

fn render(scene: &Scene, width: i64, height: i64) -> Vec<u8> {
    let mut pixels = Vec::with_capacity((width * height * 3) as usize);
    let eye = vec3(0.0, 1.0, -4.0);
    let aspect = width as f64 / height as f64;
    for py in 0..height {
        for px in 0..width {
            let mut color = vec3(0.0, 0.0, 0.0);
            for sy in 0..2 {
                for sx in 0..2 {
                    let u = ((px as f64 + (sx as f64 + 0.5) / 2.0) / width as f64 * 2.0 - 1.0) * aspect;
                    let v = 1.0 - (py as f64 + (sy as f64 + 0.5) / 2.0) / height as f64 * 2.0;
                    let ray = Ray { origin: eye, dir: vec3(u, v, 1.5).normalized() };
                    color = color + trace(scene, ray, 0);
                }
            }
            let c = color * 0.25;
            pixels.extend_from_slice(&[channel(c.x), channel(c.y), channel(c.z)]);
        }
    }
    pixels
}

fn main() {
    let mut spheres = vec![Sphere { center: vec3(0.0, -1000.0, 0.0), radius: 1000.0, color: vec3(0.6, 0.6, 0.5), reflect: 0.2 }];
    for i in 0..9 {
        let a = (i % 3) as f64 - 1.0;
        let b = (i / 3) as f64;
        spheres.push(Sphere {
            center: vec3(a * 1.3, 0.5 + 0.1 * (i % 2) as f64, b * 1.6 + 0.5),
            radius: 0.5,
            color: vec3(0.3 + 0.2 * (i % 3) as f64, 0.4 + 0.15 * (i % 4) as f64, 0.9 - 0.1 * i as f64),
            reflect: if i % 2 == 0 { 0.5 } else { 0.0 },
        });
    }
    let scene = Scene { spheres, light: vec3(5.0, 8.0, -6.0) };
    let pixels = render(&scene, 800, 600);
    let mut sum: i64 = 0;
    let mut checksum: i64 = 0;
    for &b in &pixels {
        sum += b as i64;
        checksum = (checksum * 31 + b as i64) & 1099511627775;
    }
    println!("{}", sum / (800 * 600 * 3));
    println!("{}", checksum);
}
