// Generated directly by Glorious Stage 2 WebGPU WGSL backend (zero LLVM)

@group(0) @binding(0) var<storage, read_write> buf_0: array<u32>;
@group(0) @binding(1) var<storage, read_write> buf_1: array<u32>;
@group(0) @binding(2) var<storage, read_write> buf_2: array<u32>;
@group(0) @binding(3) var<storage, read_write> buf_3: array<u32>;
@group(0) @binding(4) var<storage, read_write> buf_4: array<u32>;
struct Params_0 {
  p0: u32,
  p1: u32,
  p2: u32,
  p3: u32,
  p4: u32,
  p5: u32,
  p6: u32,
  p7: u32,
};
@group(0) @binding(5) var<uniform> params_0: Params_0;

@compute @workgroup_size(64, 1, 1)
fn verlet_integrate_gpu(
  @builtin(local_invocation_id) lid: vec3<u32>,
  @builtin(workgroup_id) wid: vec3<u32>,
  @builtin(num_workgroups) nwg: vec3<u32>,
  @builtin(subgroup_invocation_id) sub_lid: u32,
  @builtin(subgroup_size) sub_sz: u32
) {
  var v0: u32 = 0u;
  var v1: u32 = 0u;
  var v2: u32 = 0u;
  var v3: u32 = 0u;
  var v4: u32 = 0u;
  var v5: u32 = 0u;
  var v6: u32 = 0u;
  var v7: u32 = 0u;
  var v8: u32 = 0u;
  var v9: u32 = 0u;
  var v10: u32 = 0u;
  var v11: u32 = 0u;
  var v12: u32 = 0u;
  var v13: bool = false;
  var v14: bool = false;
  var v15: bool = false;
  var v16: bool = false;
  var v17: bool = false;
  var v18: bool = false;
  var v19: bool = false;
  var v20: bool = false;
  var v21: bool = false;
  var v22: bool = false;
  var v23: bool = false;
  var v24: bool = false;
  var v25: bool = false;
  var v26: u32 = 0u;
  var v27: u32 = 0u;
  var v28: u32 = 0u;
  var v29: u32 = 0u;
  var v30: u32 = 0u;
  var v31: bool = false;
  var v32: u32 = 0u;
  var v33: u32 = 0u;
  var v34: bool = false;
  var v35: u32 = 0u;
  var v36: bool = false;
  var v37: bool = false;
  var v38: u32 = 0u;
  var v39: u32 = 0u;
  var v40: bool = false;
  var v41: u32 = 0u;
  var v42: u32 = 0u;
  var v43: bool = false;
  var v44: u32 = 0u;
  var v45: bool = false;
  var v46: bool = false;
  var v47: bool = false;
  var v48: bool = false;
  var v49: u32 = 0u;
  var v50: u32 = 0u;
  var v51: u32 = 0u;
  var v52: bool = false;
  var v53: u32 = 0u;
  var v54: u32 = 0u;
  var v55: bool = false;
  var v56: u32 = 0u;
  var v57: bool = false;
  var v58: bool = false;
  var v59: u32 = 0u;
  var v60: u32 = 0u;
  var v61: bool = false;
  var v62: u32 = 0u;
  var v63: u32 = 0u;
  var v64: bool = false;
  var v65: u32 = 0u;
  var v66: bool = false;
  var v67: bool = false;
  var v68: bool = false;
  var v69: bool = false;
  var v70: bool = false;
  var v71: f32 = 0.0;
  var v72: u32 = 0u;
  var v73: f32 = 0.0;
  var v74: u32 = 0u;
  var v75: f32 = 0.0;
  var v76: u32 = 0u;
  var v77: f32 = 0.0;
  var v78: u32 = 0u;
  var v79: f32 = 0.0;
  var v80: f32 = 0.0;
  var v81: f32 = 0.0;
  var v82: u32 = 0u;
  var v83: f32 = 0.0;
  var v84: f32 = 0.0;
  var v85: f32 = 0.0;
  var v86: u32 = 0u;
  var v87: f32 = 0.0;
  var v88: f32 = 0.0;
  var v89: f32 = 0.0;
  var v90: u32 = 0u;
  var v91: f32 = 0.0;
  var v92: f32 = 0.0;
  var v93: f32 = 0.0;
  var v94: u32 = 0u;
  var v95: u32 = 0u;
  var v96: u32 = 0u;
  var v97: f32 = 0.0;
  var v98: f32 = 0.0;
  var v99: f32 = 0.0;
  var v100: u32 = 0u;
  var v101: f32 = 0.0;
  var v102: f32 = 0.0;
  var v103: f32 = 0.0;
  var v104: f32 = 0.0;
  var v105: u32 = 0u;
  var v106: u32 = 0u;
  var v107: f32 = 0.0;
  var v108: f32 = 0.0;
  var v109: f32 = 0.0;
  var v110: u32 = 0u;
  var v111: f32 = 0.0;
  var v112: f32 = 0.0;
  var v113: f32 = 0.0;
  var v114: u32 = 0u;
  var v115: f32 = 0.0;
  var v116: f32 = 0.0;
  var v117: u32 = 0u;
  var v118: u32 = 0u;
  var v119: u32 = 0u;
  var v120: f32 = 0.0;
  var v121: f32 = 0.0;
  var v122: f32 = 0.0;
  var v123: f32 = 0.0;
  var v124: u32 = 0u;
  var v125: u32 = 0u;
  var v126: f32 = 0.0;
  var v127: f32 = 0.0;
  var v128: f32 = 0.0;
  var v129: u32 = 0u;
  var v130: f32 = 0.0;
  var v131: f32 = 0.0;
  var v132: f32 = 0.0;
  var v133: u32 = 0u;
  var v134: u32 = 0u;
  var v135: f32 = 0.0;
  var v136: f32 = 0.0;
  var v137: f32 = 0.0;
  var v138: u32 = 0u;
  var v139: u32 = 0u;
  var v140: f32 = 0.0;
  var v141: f32 = 0.0;
  var v142: f32 = 0.0;
  var v143: f32 = 0.0;
  var v144: u32 = 0u;
  var v145: f32 = 0.0;
  var v146: f32 = 0.0;
  var v147: f32 = 0.0;
  var v148: u32 = 0u;
  var v149: f32 = 0.0;
  var v150: f32 = 0.0;
  var v151: f32 = 0.0;
  var v152: u32 = 0u;
  var v153: f32 = 0.0;
  var v154: f32 = 0.0;
  var v155: f32 = 0.0;
  var v156: u32 = 0u;
  var v157: u32 = 0u;
  var v158: f32 = 0.0;
  var v159: f32 = 0.0;
  var v160: f32 = 0.0;
  var v161: f32 = 0.0;
  var v162: u32 = 0u;
  var v163: f32 = 0.0;
  var v164: f32 = 0.0;
  var v165: f32 = 0.0;
  var v166: u32 = 0u;
  var v167: f32 = 0.0;
  var v168: f32 = 0.0;
  var v169: f32 = 0.0;
  var v170: u32 = 0u;
  var v171: f32 = 0.0;
  var v172: f32 = 0.0;
  var v173: f32 = 0.0;
  var v174: u32 = 0u;
  var v175: f32 = 0.0;
  var v176: f32 = 0.0;
  var v177: f32 = 0.0;
  var v178: f32 = 0.0;
  var v179: u32 = 0u;
  var v180: bool = false;
  var v181: bool = false;
  var v182: bool = false;
  var v183: u32 = 0u;
  var v184: bool = false;
  var v185: bool = false;
  var v186: bool = false;
  var v187: bool = false;
  var v188: bool = false;
  var v189: f32 = 0.0;
  var v190: u32 = 0u;
  var v191: u32 = 0u;
  var v192: bool = false;
  var v193: bool = false;
  v5 = params_0.p0;
  v6 = params_0.p1;
  v7 = params_0.p2;
  v8 = params_0.p3;
  v9 = params_0.p4;
  v10 = params_0.p5;
  v11 = params_0.p6;
  v12 = params_0.p7;
  var _bb: u32 = 0u;
  loop {
    switch (_bb) {
      case 0u: {
    v189 = bitcast<f32>(3157539160u);
    v26 = wid.x;
    v27 = 64u;
    v28 = v26 * v27;
    v29 = lid.x;
    v30 = v28 + v29;
    v45 = v30 < v12;
        if (v45) {
          _bb = 1u;
        } else {
          _bb = 4u;
        }
      }
      case 1u: {
    v49 = v30;
    v50 = buf_4[v49];
    v51 = 0u;
    v66 = v50 == v51;
        if (v66) {
          _bb = 2u;
        } else {
          _bb = 3u;
        }
      }
      case 2u: {
    v71 = bitcast<f32>(buf_0[v49]);
    v73 = bitcast<f32>(buf_1[v49]);
    v75 = bitcast<f32>(buf_2[v49]);
    v77 = bitcast<f32>(buf_3[v49]);
    v81 = v71 - v75;
    v84 = bitcast<f32>(v6);
    v85 = v81 * v84;
    v89 = v73 - v77;
    v93 = v89 * v84;
    v97 = bitcast<f32>(v9);
    v98 = bitcast<f32>(1075419546u);
    v99 = v97 * v98;
    v102 = bitcast<f32>(1016296636u);
    v104 = fma(v73, v102, v99);
    v113 = fma(v71, v189, v104);
    v116 = sin(v113);
    v121 = bitcast<f32>(1057803469u);
    v122 = bitcast<f32>(1059481190u);
    v123 = fma(v116, v121, v122);
    v126 = bitcast<f32>(1137836032u);
    v128 = v126 * v123;
    v130 = bitcast<f32>(v7);
    v132 = v130 * v128;
    v135 = bitcast<f32>(v8);
    v136 = bitcast<f32>(1141309440u);
    v137 = v135 * v136;
    v141 = bitcast<f32>(v5);
    v143 = fma(v132, v141, v85);
    v147 = v71 + v143;
    v149 = bitcast<f32>(1082130432u);
    v151 = max(v149, v147);
    v153 = bitcast<f32>(v10);
    v155 = min(v153, v151);
    v161 = fma(v137, v141, v93);
    v165 = v73 + v161;
    v169 = max(v149, v165);
    v171 = bitcast<f32>(v11);
    v173 = min(v171, v169);
    buf_2[v49] = bitcast<u32>(v71);
    buf_3[v49] = bitcast<u32>(v73);
    buf_0[v49] = bitcast<u32>(v155);
    buf_1[v49] = bitcast<u32>(v173);
        _bb = 3u;
      }
      case 3u: {
        _bb = 4u;
      }
      case 4u: {
        return;
      }
      default: { break; }
    }
  }
}
