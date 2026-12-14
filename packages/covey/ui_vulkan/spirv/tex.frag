#version 450
layout(early_fragment_tests) in;
layout(set = 0, binding = 0) uniform sampler2D u_tex;
layout(location = 0) in vec2 v_uv;
layout(location = 0) out vec4 out_col;
void main() {
    vec4 c = texture(u_tex, v_uv);
    out_col = vec4(c.rgb, 1.0);
}
