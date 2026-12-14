#version 450

layout(location = 0) in vec3 in_pos;
layout(location = 1) in vec4 in_col;
layout(location = 2) in vec2 in_em;
layout(location = 3) in uint in_glyph;

layout(push_constant) uniform ViewportPC {
    vec2 inv_size;
} pc;

layout(location = 0) out vec4 v_col;
layout(location = 1) out vec2 v_em;
layout(location = 2) flat out uint v_glyph;

void main() {
    gl_Position = vec4(
        in_pos.x * pc.inv_size.x * 2.0 - 1.0,
        in_pos.y * pc.inv_size.y * 2.0 - 1.0,
        in_pos.z,
        1.0
    );
    v_col = in_col;
    v_em = in_em;
    v_glyph = in_glyph;
}
