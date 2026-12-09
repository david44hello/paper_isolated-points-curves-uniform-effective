# Kernel axiom audit

Lean reported dependencies for 50 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 32.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsolatedPoints085.card_GL_lt` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.card_GL_two_g_zmod_three_lt` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.card_chartIndex` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.charpoly_permMatrix_eq_prod` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chart_cutout_weight` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chart_cutout_weight_all` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chart_cutout_weight_fin` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chart_cutout_weight_of_brill` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chowCoord_eq_iff_perm` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chowCoord_fixed` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chowCoord_rational_iff` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chow_specialization` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.chow_specialization_root` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.fermat_block_sizes` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.fermat_hyperplane_jacobian_independent` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.fermat_hyperplane_section_smooth` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.fermat_projection_center` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.fermat_two_block_impossible` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.finrank_diagonal` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.finrank_fixed_add_codim` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.finrank_fixed_perm_action` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.lem_2_2_part3_numeric` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.no_pseudoReflection_perm_action` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.octic_branch_curve_smooth` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.parts_card_lt_of_ne_one` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.perm_action_det` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.perm_action_det_pow_even` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.powerSumDegreeBound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.power_sum_cutout` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.power_sums_eq_zero_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.psum_eq_aeval_esymm` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.rational_cycle_chart` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.reidTaiAngles_mem` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.reidTai_age` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.reidTai_age_ge` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.reidTai_eigenvalues` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.spectral_descent` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.spectral_floor_int_matrix` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.spectral_floor_int_poly` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.spectral_floor_selfAdjoint` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.spectral_floor_selfAdjoint_of_isRoot` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.tate_telescoping` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.thm_3_1_step1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.thm_3_1_step1_cover` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.tricanonical_chart_cutout` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.tricanonical_chart_cutout_all` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085.vandermonde_chart_cover` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085Registry.lem_4_4_spectral_descent` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsolatedPoints085Registry.lem_6_1_reid_tai_stabilizer` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
