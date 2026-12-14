#version 450

layout(push_constant) uniform TexPC {
    vec4 rect;   // x, y, w, h
    vec4 params; // inv_w, inv_h, z, 0
} pc;

layout(location = 0) out vec2 v_uv;

void main() {
    float u = float(gl_VertexIndex & 1);
    float v = float((gl_VertexIndex >> 1) & 1);
    float px = pc.rect.x + u * pc.rect.z;
    float py = pc.rect.y + v * pc.rect.w;
    gl_Position = vec4(
        px * pc.params.x * 2.0 - 1.0,
        py * pc.params.y * 2.0 - 1.0,
        pc.params.z,
        1.0
    );
    v_uv = vec2(u, v);
}
