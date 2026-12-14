#version 450

layout(early_fragment_tests) in;

struct SlugGlyph {
    float x_min;
    float y_min;
    float x_max;
    float y_max;
    uint h_band_offset;
    uint v_band_offset;
    uint num_h_bands;
    uint num_v_bands;
};

struct SlugCurve {
    vec2 p1;
    vec2 p2;
    vec2 p3;
    vec2 pad;
};

layout(std430, set = 0, binding = 0) readonly buffer GlyphBuf {
    SlugGlyph glyphs[];
};

layout(std430, set = 0, binding = 1) readonly buffer BandBuf {
    uvec2 bands[];
};

layout(std430, set = 0, binding = 2) readonly buffer CurveBuf {
    SlugCurve curves[];
};

layout(location = 0) in vec4 v_col;
layout(location = 1) in vec2 v_em;
layout(location = 2) flat in uint v_glyph;

layout(location = 0) out vec4 out_col;

// Eric Lengyel's public-domain Slug root-eligibility code (JCGT 2017).
uint calc_root_code(float y1, float y2, float y3) {
    uint i1 = floatBitsToUint(y1) >> 31u;
    uint i2 = floatBitsToUint(y2) >> 30u;
    uint i3 = floatBitsToUint(y3) >> 29u;
    uint shift = (i2 & 2u) | (i1 & ~2u);
    shift = (i3 & 4u) | (shift & ~4u);
    return (0x2E74u >> shift) & 0x0101u;
}

vec2 solve_horiz_poly(vec2 p1, vec2 p2, vec2 p3) {
    vec2 a = p1 - 2.0 * p2 + p3;
    vec2 b = p1 - p2;
    float ra = 1.0 / a.y;
    float rb = 0.5 / b.y;
    float d = sqrt(max(b.y * b.y - a.y * p1.y, 0.0));
    float t1 = (b.y - d) * ra;
    float t2 = (b.y + d) * ra;
    if (abs(a.y) < 1.0 / 65536.0) {
        t1 = p1.y * rb;
        t2 = t1;
    }
    return vec2((a.x * t1 - 2.0 * b.x) * t1 + p1.x,
                (a.x * t2 - 2.0 * b.x) * t2 + p1.x);
}

vec2 solve_vert_poly(vec2 p1, vec2 p2, vec2 p3) {
    vec2 a = p1 - 2.0 * p2 + p3;
    vec2 b = p1 - p2;
    float ra = 1.0 / a.x;
    float rb = 0.5 / b.x;
    float d = sqrt(max(b.x * b.x - a.x * p1.x, 0.0));
    float t1 = (b.x - d) * ra;
    float t2 = (b.x + d) * ra;
    if (abs(a.x) < 1.0 / 65536.0) {
        t1 = p1.x * rb;
        t2 = t1;
    }
    return vec2((a.y * t1 - 2.0 * b.y) * t1 + p1.y,
                (a.y * t2 - 2.0 * b.y) * t2 + p1.y);
}

void main() {
    SlugGlyph g = glyphs[v_glyph];
    vec2 ems_per_px = max(fwidth(v_em), vec2(1.0 / 65536.0));
    vec2 px_per_em = 1.0 / ems_per_px;

    float xcov = 0.0;
    float xwgt = 0.0;
    float dy = max(g.y_max - g.y_min, 1.0 / 65536.0);
    int h_idx = clamp(int(((v_em.y - g.y_min) / dy) * float(g.num_h_bands)), 0, int(g.num_h_bands) - 1);
    uvec2 h_band = bands[g.h_band_offset + uint(h_idx)];
    for (uint i = 0u; i < h_band.y; i++) {
        SlugCurve c = curves[h_band.x + i];
        vec2 p1 = c.p1 - v_em;
        vec2 p2 = c.p2 - v_em;
        vec2 p3 = c.p3 - v_em;
        if (max(max(p1.x, p2.x), p3.x) * px_per_em.x < -0.5) {
            break;
        }
        uint code = calc_root_code(p1.y, p2.y, p3.y);
        if (code != 0u) {
            vec2 r = solve_horiz_poly(p1, p2, p3) * px_per_em.x;
            if ((code & 1u) != 0u) {
                xcov += clamp(r.x + 0.5, 0.0, 1.0);
                xwgt = max(xwgt, clamp(1.0 - abs(r.x) * 2.0, 0.0, 1.0));
            }
            if (code > 1u) {
                xcov -= clamp(r.y + 0.5, 0.0, 1.0);
                xwgt = max(xwgt, clamp(1.0 - abs(r.y) * 2.0, 0.0, 1.0));
            }
        }
    }

    float ycov = 0.0;
    float ywgt = 0.0;
    float dx = max(g.x_max - g.x_min, 1.0 / 65536.0);
    int v_idx = clamp(int(((v_em.x - g.x_min) / dx) * float(g.num_v_bands)), 0, int(g.num_v_bands) - 1);
    uvec2 v_band = bands[g.v_band_offset + uint(v_idx)];
    for (uint i = 0u; i < v_band.y; i++) {
        SlugCurve c = curves[v_band.x + i];
        vec2 p1 = c.p1 - v_em;
        vec2 p2 = c.p2 - v_em;
        vec2 p3 = c.p3 - v_em;
        if (max(max(p1.y, p2.y), p3.y) * px_per_em.y < -0.5) {
            break;
        }
        uint code = calc_root_code(p1.x, p2.x, p3.x);
        if (code != 0u) {
            vec2 r = solve_vert_poly(p1, p2, p3) * px_per_em.y;
            if ((code & 1u) != 0u) {
                ycov -= clamp(r.x + 0.5, 0.0, 1.0);
                ywgt = max(ywgt, clamp(1.0 - abs(r.x) * 2.0, 0.0, 1.0));
            }
            if (code > 1u) {
                ycov += clamp(r.y + 0.5, 0.0, 1.0);
                ywgt = max(ywgt, clamp(1.0 - abs(r.y) * 2.0, 0.0, 1.0));
            }
        }
    }

    float cov = max(
        abs(xcov * xwgt + ycov * ywgt) / max(xwgt + ywgt, 1.0 / 65536.0),
        min(abs(xcov), abs(ycov))
    );
    cov = clamp(cov, 0.0, 1.0);
    out_col = vec4(v_col.rgb, v_col.a * cov);
}
