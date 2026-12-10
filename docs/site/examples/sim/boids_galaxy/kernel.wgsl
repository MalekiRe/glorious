// Generated directly by Glorious Stage 2 WebGPU WGSL backend (zero LLVM)

@group(0) @binding(0) var<storage, read_write> buf_0: array<u32>;
@group(0) @binding(1) var<storage, read_write> buf_1: array<u32>;
@group(0) @binding(2) var<storage, read_write> buf_2: array<u32>;
@group(0) @binding(3) var<storage, read_write> buf_3: array<u32>;
struct Params_0 {
  p0: u32,
  p1: u32,
  p2: u32,
  p3: u32,
  p4: u32,
  p5: u32,
  p6: u32,
  p7: u32,
  p8: u32,
};
@group(0) @binding(4) var<uniform> params_0: Params_0;

@compute @workgroup_size(64, 1, 1)
fn step_galaxy_gpu(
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
  var v49: bool = false;
  var v50: u32 = 0u;
  var v51: f32 = 0.0;
  var v52: u32 = 0u;
  var v53: f32 = 0.0;
  var v54: u32 = 0u;
  var v55: f32 = 0.0;
  var v56: u32 = 0u;
  var v57: f32 = 0.0;
  var v58: u32 = 0u;
  var v59: f32 = 0.0;
  var v60: f32 = 0.0;
  var v61: f32 = 0.0;
  var v62: u32 = 0u;
  var v63: f32 = 0.0;
  var v64: f32 = 0.0;
  var v65: f32 = 0.0;
  var v66: u32 = 0u;
  var v67: f32 = 0.0;
  var v68: f32 = 0.0;
  var v69: f32 = 0.0;
  var v70: f32 = 0.0;
  var v71: u32 = 0u;
  var v72: f32 = 0.0;
  var v73: f32 = 0.0;
  var v74: f32 = 0.0;
  var v75: f32 = 0.0;
  var v76: u32 = 0u;
  var v77: f32 = 0.0;
  var v78: f32 = 0.0;
  var v79: u32 = 0u;
  var v80: f32 = 0.0;
  var v81: f32 = 0.0;
  var v82: f32 = 0.0;
  var v83: u32 = 0u;
  var v84: f32 = 0.0;
  var v85: f32 = 0.0;
  var v86: f32 = 0.0;
  var v87: u32 = 0u;
  var v88: f32 = 0.0;
  var v89: f32 = 0.0;
  var v90: f32 = 0.0;
  var v91: u32 = 0u;
  var v92: f32 = 0.0;
  var v93: f32 = 0.0;
  var v94: f32 = 0.0;
  var v95: u32 = 0u;
  var v96: f32 = 0.0;
  var v97: f32 = 0.0;
  var v98: f32 = 0.0;
  var v99: u32 = 0u;
  var v100: f32 = 0.0;
  var v101: f32 = 0.0;
  var v102: f32 = 0.0;
  var v103: f32 = 0.0;
  var v104: u32 = 0u;
  var v105: f32 = 0.0;
  var v106: f32 = 0.0;
  var v107: f32 = 0.0;
  var v108: f32 = 0.0;
  var v109: u32 = 0u;
  var v110: f32 = 0.0;
  var v111: f32 = 0.0;
  var v112: u32 = 0u;
  var v113: f32 = 0.0;
  var v114: f32 = 0.0;
  var v115: f32 = 0.0;
  var v116: u32 = 0u;
  var v117: f32 = 0.0;
  var v118: f32 = 0.0;
  var v119: f32 = 0.0;
  var v120: u32 = 0u;
  var v121: f32 = 0.0;
  var v122: f32 = 0.0;
  var v123: f32 = 0.0;
  var v124: u32 = 0u;
  var v125: f32 = 0.0;
  var v126: f32 = 0.0;
  var v127: f32 = 0.0;
  var v128: u32 = 0u;
  var v129: f32 = 0.0;
  var v130: f32 = 0.0;
  var v131: f32 = 0.0;
  var v132: f32 = 0.0;
  var v133: u32 = 0u;
  var v134: f32 = 0.0;
  var v135: f32 = 0.0;
  var v136: f32 = 0.0;
  var v137: u32 = 0u;
  var v138: f32 = 0.0;
  var v139: f32 = 0.0;
  var v140: f32 = 0.0;
  var v141: f32 = 0.0;
  var v142: u32 = 0u;
  var v143: f32 = 0.0;
  var v144: f32 = 0.0;
  var v145: f32 = 0.0;
  var v146: f32 = 0.0;
  var v147: u32 = 0u;
  var v148: f32 = 0.0;
  var v149: f32 = 0.0;
  var v150: f32 = 0.0;
  var v151: u32 = 0u;
  var v152: f32 = 0.0;
  var v153: f32 = 0.0;
  var v154: f32 = 0.0;
  var v155: f32 = 0.0;
  var v156: u32 = 0u;
  var v157: f32 = 0.0;
  var v158: f32 = 0.0;
  var v159: f32 = 0.0;
  var v160: u32 = 0u;
  var v161: f32 = 0.0;
  var v162: f32 = 0.0;
  var v163: f32 = 0.0;
  var v164: f32 = 0.0;
  var v165: u32 = 0u;
  var v166: f32 = 0.0;
  var v167: f32 = 0.0;
  var v168: f32 = 0.0;
  var v169: f32 = 0.0;
  var v170: u32 = 0u;
  var v171: f32 = 0.0;
  var v172: f32 = 0.0;
  var v173: f32 = 0.0;
  var v174: f32 = 0.0;
  var v175: u32 = 0u;
  var v176: bool = false;
  var v177: bool = false;
  var v178: bool = false;
  var v179: bool = false;
  var v180: u32 = 0u;
  var v181: bool = false;
  v4 = params_0.p0;
  v5 = params_0.p1;
  v6 = params_0.p2;
  v7 = params_0.p3;
  v8 = params_0.p4;
  v9 = params_0.p5;
  v10 = params_0.p6;
  v11 = params_0.p7;
  v12 = params_0.p8;
  var _bb: u32 = 0u;
  loop {
    switch (_bb) {
      case 0u: {
    v26 = wid.x;
    v27 = 64u;
    v28 = v26 * v27;
    v29 = lid.x;
    v30 = v28 + v29;
    v45 = v30 < v12;
        if (v45) {
          _bb = 1u;
        } else {
          _bb = 2u;
        }
      }
      case 1u: {
    v50 = v30;
    v51 = bitcast<f32>(buf_0[v50]);
    v53 = bitcast<f32>(buf_1[v50]);
    v55 = bitcast<f32>(buf_2[v50]);
    v57 = bitcast<f32>(buf_3[v50]);
    v59 = bitcast<f32>(v4);
    v61 = v59 - v51;
    v63 = bitcast<f32>(v5);
    v65 = v63 - v53;
    v69 = bitcast<f32>(v9);
    v70 = fma(v65, v65, v69);
    v75 = fma(v61, v61, v70);
    v78 = inverseSqrt(v75);
    v82 = v78 * v78;
    v86 = v78 * v82;
    v88 = bitcast<f32>(v8);
    v90 = v88 * v86;
    v92 = bitcast<f32>(v6);
    v94 = v92 - v51;
    v96 = bitcast<f32>(v7);
    v98 = v96 - v53;
    v103 = fma(v98, v98, v69);
    v108 = fma(v94, v94, v103);
    v111 = inverseSqrt(v108);
    v115 = v111 * v111;
    v119 = v111 * v115;
    v123 = v88 * v119;
    v127 = v94 * v123;
    v132 = fma(v61, v90, v127);
    v136 = v98 * v123;
    v141 = fma(v65, v90, v136);
    v144 = bitcast<f32>(v10);
    v146 = fma(v132, v144, v55);
    v149 = bitcast<f32>(v11);
    v150 = v146 * v149;
    v155 = fma(v141, v144, v57);
    v159 = v155 * v149;
    v164 = fma(v150, v144, v51);
    v169 = fma(v159, v144, v53);
    buf_0[v50] = bitcast<u32>(v164);
    buf_1[v50] = bitcast<u32>(v169);
    buf_2[v50] = bitcast<u32>(v150);
    buf_3[v50] = bitcast<u32>(v159);
        _bb = 2u;
      }
      case 2u: {
        return;
      }
      default: { break; }
    }
  }
}
@group(1) @binding(0) var<storage, read_write> buf_0: array<u32>;
@group(1) @binding(1) var<storage, read_write> buf_1: array<u32>;
@group(1) @binding(2) var<storage, read_write> buf_2: array<u32>;
@group(1) @binding(3) var<storage, read_write> buf_3: array<u32>;
struct Params_1 {
  p0: u32,
  p1: u32,
  p2: u32,
  p3: u32,
  p4: u32,
  p5: u32,
};
@group(1) @binding(4) var<uniform> params_1: Params_1;

@compute @workgroup_size(64, 1, 1)
fn step_boids_attractor_gpu(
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
  var v10: bool = false;
  var v11: bool = false;
  var v12: bool = false;
  var v13: bool = false;
  var v14: bool = false;
  var v15: bool = false;
  var v16: bool = false;
  var v17: bool = false;
  var v18: bool = false;
  var v19: bool = false;
  var v20: u32 = 0u;
  var v21: u32 = 0u;
  var v22: u32 = 0u;
  var v23: u32 = 0u;
  var v24: u32 = 0u;
  var v25: bool = false;
  var v26: u32 = 0u;
  var v27: u32 = 0u;
  var v28: bool = false;
  var v29: u32 = 0u;
  var v30: bool = false;
  var v31: bool = false;
  var v32: u32 = 0u;
  var v33: u32 = 0u;
  var v34: bool = false;
  var v35: u32 = 0u;
  var v36: u32 = 0u;
  var v37: bool = false;
  var v38: u32 = 0u;
  var v39: bool = false;
  var v40: bool = false;
  var v41: bool = false;
  var v42: bool = false;
  var v43: u32 = 0u;
  var v44: f32 = 0.0;
  var v45: u32 = 0u;
  var v46: f32 = 0.0;
  var v47: u32 = 0u;
  var v48: f32 = 0.0;
  var v49: u32 = 0u;
  var v50: f32 = 0.0;
  var v51: u32 = 0u;
  var v52: f32 = 0.0;
  var v53: f32 = 0.0;
  var v54: f32 = 0.0;
  var v55: u32 = 0u;
  var v56: f32 = 0.0;
  var v57: f32 = 0.0;
  var v58: f32 = 0.0;
  var v59: u32 = 0u;
  var v60: u32 = 0u;
  var v61: f32 = 0.0;
  var v62: f32 = 0.0;
  var v63: f32 = 0.0;
  var v64: f32 = 0.0;
  var v65: u32 = 0u;
  var v66: f32 = 0.0;
  var v67: f32 = 0.0;
  var v68: f32 = 0.0;
  var v69: f32 = 0.0;
  var v70: u32 = 0u;
  var v71: f32 = 0.0;
  var v72: f32 = 0.0;
  var v73: u32 = 0u;
  var v74: f32 = 0.0;
  var v75: f32 = 0.0;
  var v76: f32 = 0.0;
  var v77: u32 = 0u;
  var v78: f32 = 0.0;
  var v79: f32 = 0.0;
  var v80: f32 = 0.0;
  var v81: u32 = 0u;
  var v82: f32 = 0.0;
  var v83: f32 = 0.0;
  var v84: f32 = 0.0;
  var v85: f32 = 0.0;
  var v86: u32 = 0u;
  var v87: bool = false;
  var v88: f32 = 0.0;
  var v89: f32 = 0.0;
  var v90: f32 = 0.0;
  var v91: f32 = 0.0;
  var v92: u32 = 0u;
  var v93: bool = false;
  var v94: u32 = 0u;
  var v95: u32 = 0u;
  var v96: u32 = 0u;
  var v97: u32 = 0u;
  var v98: u32 = 0u;
  var v99: f32 = 0.0;
  var v100: f32 = 0.0;
  var v101: f32 = 0.0;
  var v102: f32 = 0.0;
  var v103: u32 = 0u;
  var v104: f32 = 0.0;
  var v105: f32 = 0.0;
  var v106: f32 = 0.0;
  var v107: f32 = 0.0;
  var v108: u32 = 0u;
  var v109: f32 = 0.0;
  var v110: f32 = 0.0;
  var v111: u32 = 0u;
  var v112: f32 = 0.0;
  var v113: f32 = 0.0;
  var v114: f32 = 0.0;
  var v115: u32 = 0u;
  var v116: u32 = 0u;
  var v117: u32 = 0u;
  var v118: u32 = 0u;
  var v119: f32 = 0.0;
  var v120: f32 = 0.0;
  var v121: u32 = 0u;
  var v122: u32 = 0u;
  var v123: u32 = 0u;
  var v124: f32 = 0.0;
  var v125: f32 = 0.0;
  var v126: u32 = 0u;
  var v127: f32 = 0.0;
  var v128: f32 = 0.0;
  var v129: bool = false;
  var v130: u32 = 0u;
  var v131: u32 = 0u;
  var v132: bool = false;
  var v133: u32 = 0u;
  var v134: bool = false;
  var v135: bool = false;
  var v136: u32 = 0u;
  var v137: u32 = 0u;
  var v138: bool = false;
  var v139: u32 = 0u;
  var v140: u32 = 0u;
  var v141: bool = false;
  var v142: u32 = 0u;
  var v143: bool = false;
  var v144: bool = false;
  var v145: bool = false;
  var v146: bool = false;
  var v147: u32 = 0u;
  var v148: f32 = 0.0;
  var v149: f32 = 0.0;
  var v150: f32 = 0.0;
  var v151: u32 = 0u;
  var v152: u32 = 0u;
  var v153: f32 = 0.0;
  var v154: f32 = 0.0;
  var v155: f32 = 0.0;
  var v156: u32 = 0u;
  var v157: u32 = 0u;
  var v158: bool = false;
  var v159: bool = false;
  var v160: bool = false;
  var v161: u32 = 0u;
  var v162: f32 = 0.0;
  var v163: f32 = 0.0;
  var v164: f32 = 0.0;
  var v165: f32 = 0.0;
  var v166: u32 = 0u;
  var v167: f32 = 0.0;
  var v168: u32 = 0u;
  var v169: f32 = 0.0;
  var v170: f32 = 0.0;
  var v171: f32 = 0.0;
  var v172: f32 = 0.0;
  var v173: u32 = 0u;
  var v174: f32 = 0.0;
  var v175: u32 = 0u;
  var v176: f32 = 0.0;
  var v177: u32 = 0u;
  var v178: f32 = 0.0;
  var v179: u32 = 0u;
  var v180: bool = false;
  var v181: bool = false;
  var v182: bool = false;
  var v183: bool = false;
  var v184: bool = false;
  var v185: u32 = 0u;
  var v186: u32 = 0u;
  var v187: bool = false;
  var v188: bool = false;
  var v189: u32 = 0u;
  var v190: u32 = 0u;
  var v191: u32 = 0u;
  var v192: u32 = 0u;
  var v193: u32 = 0u;
  var v194: u32 = 0u;
  v4 = params_1.p0;
  v5 = params_1.p1;
  v6 = params_1.p2;
  v7 = params_1.p3;
  v8 = params_1.p4;
  v9 = params_1.p5;
  var _bb: u32 = 0u;
  loop {
    switch (_bb) {
      case 0u: {
    v20 = wid.x;
    v21 = 64u;
    v22 = v20 * v21;
    v23 = lid.x;
    v24 = v22 + v23;
    v39 = v24 < v9;
        if (v39) {
          _bb = 1u;
        } else {
          _bb = 4u;
        }
      }
      case 1u: {
    v43 = v24;
    v44 = bitcast<f32>(buf_0[v43]);
    v46 = bitcast<f32>(buf_1[v43]);
    v48 = bitcast<f32>(buf_2[v43]);
    v50 = bitcast<f32>(buf_3[v43]);
    v52 = bitcast<f32>(v4);
    v54 = v52 - v44;
    v56 = bitcast<f32>(v5);
    v58 = v56 - v46;
    v63 = bitcast<f32>(1125122048u);
    v64 = fma(v58, v58, v63);
    v69 = fma(v54, v54, v64);
    v72 = inverseSqrt(v69);
    v75 = bitcast<f32>(v8);
    v76 = v72 * v75;
    v78 = bitcast<f32>(v6);
    v80 = v78 * v76;
    v85 = fma(v54, v80, v48);
    v86 = bitcast<u32>(v85);
    v91 = fma(v58, v80, v50);
    v92 = bitcast<u32>(v91);
    v101 = bitcast<f32>(953267991u);
    v102 = fma(v91, v91, v101);
    v107 = fma(v85, v85, v102);
    v110 = inverseSqrt(v107);
    v112 = bitcast<f32>(v7);
    v114 = v112 * v110;
    v120 = v114;
    v124 = bitcast<f32>(1065353216u);
    v125 = v124;
    v129 = v120 < v125;
        if (v129) {
          _bb = 2u;
        } else {
    let _t0 = v86;
    let _t1 = v92;
    v193 = _t0;
    v194 = _t1;
          _bb = 3u;
        }
      }
      case 2u: {
    v150 = v85 * v114;
    v151 = bitcast<u32>(v150);
    v155 = v91 * v114;
    v156 = bitcast<u32>(v155);
    let _t0 = v151;
    let _t1 = v156;
    v193 = _t0;
    v194 = _t1;
        _bb = 3u;
      }
      case 3u: {
    v162 = bitcast<f32>(v193);
    v165 = fma(v162, v75, v44);
    buf_0[v43] = bitcast<u32>(v165);
    v169 = bitcast<f32>(v194);
    v172 = fma(v169, v75, v46);
    buf_1[v43] = bitcast<u32>(v172);
    buf_2[v43] = bitcast<u32>(v162);
    buf_3[v43] = bitcast<u32>(v169);
        _bb = 4u;
      }
      case 4u: {
        return;
      }
      default: { break; }
    }
  }
}
