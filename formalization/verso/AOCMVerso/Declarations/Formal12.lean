import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "12. Applications" =>
%%%
tag := "formal-12"
number := false
%%%

:::group "section-12"
Applications
:::

:::definition "lean:AOCM.Pendulum.Parameters" (lean := "AOCM.Pendulum.Parameters") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters`

Paper: [Definition 12.1 (Simple pendulum (Newtonian model))](/chapter-12/#paper-12-1).
:::

:::definition "lean:AOCM.Pendulum.Parameters.metric" (lean := "AOCM.Pendulum.Parameters.metric") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.metric`

Paper: [Definition 12.1 (Simple pendulum (Newtonian model))](/chapter-12/#paper-12-1).
:::

:::definition "lean:AOCM.Pendulum.Parameters.potential" (lean := "AOCM.Pendulum.Parameters.potential") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.potential`

Paper: [Definition 12.1 (Simple pendulum (Newtonian model))](/chapter-12/#paper-12-1).
:::

:::definition "lean:AOCM.Pendulum.Parameters.mechanicalModel" (lean := "AOCM.Pendulum.Parameters.mechanicalModel") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.mechanicalModel`

Paper: [Definition 12.1 (Simple pendulum (Newtonian model))](/chapter-12/#paper-12-1).
:::

:::definition "lean:AOCM.Pendulum.projection" (lean := "AOCM.Pendulum.projection") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.projection`

Paper: [Definition 12.2 (Tangent projection on the circle)](/chapter-12/#paper-12-2).
:::

:::theorem "lean:AOCM.Pendulum.projection_apply" (lean := "AOCM.Pendulum.projection_apply") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.projection_apply`

Paper: [Definition 12.2 (Tangent projection on the circle)](/chapter-12/#paper-12-2).
:::

:::theorem "lean:AOCM.Pendulum.projection_existsUnique" (lean := "AOCM.Pendulum.projection_existsUnique") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.projection_existsUnique`

Paper: [Definition 12.2 (Tangent projection on the circle)](/chapter-12/#paper-12-2).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.intrinsic_equation" (lean := "AOCM.Pendulum.Parameters.intrinsic_equation") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.intrinsic_equation`

Paper: [Proposition 12.3 (Simple pendulum equation (intrinsic form))](/chapter-12/#paper-12-3).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.potential_configurationDifferential" (lean := "AOCM.Pendulum.Parameters.potential_configurationDifferential") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.potential_configurationDifferential`

Paper: [Proposition 12.3 (Simple pendulum equation (intrinsic form))](/chapter-12/#paper-12-3).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.force_flat_projection" (lean := "AOCM.Pendulum.Parameters.force_flat_projection") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.force_flat_projection`

Paper: [Proposition 12.3 (Simple pendulum equation (intrinsic form))](/chapter-12/#paper-12-3).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.ambient_equation" (lean := "AOCM.Pendulum.Parameters.ambient_equation") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.ambient_equation`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.Pendulum.ambient_acceleration" (lean := "AOCM.Pendulum.ambient_acceleration") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.ambient_acceleration`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.Pendulum.normal_acceleration" (lean := "AOCM.Pendulum.normal_acceleration") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.normal_acceleration`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.isMotion_iff_ambient_history" (lean := "AOCM.Pendulum.Parameters.isMotion_iff_ambient_history") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.isMotion_iff_ambient_history`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.ReferenceConnection.acceleration_eq_of_difference_eq_zero" (lean := "AOCM.ReferenceConnection.acceleration_eq_of_difference_eq_zero") (autoDeps := true) (parent := "section-12")
`AOCM.ReferenceConnection.acceleration_eq_of_difference_eq_zero`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.AdmissibleHistory.isMotion_iff_evolution" (lean := "AOCM.AdmissibleHistory.isMotion_iff_evolution") (autoDeps := true) (parent := "section-12")
`AOCM.AdmissibleHistory.isMotion_iff_evolution`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.Motion.toEvolutionMotion_ofEvolutionMotion" (lean := "AOCM.Motion.toEvolutionMotion_ofEvolutionMotion") (autoDeps := true) (parent := "section-12")
`AOCM.Motion.toEvolutionMotion_ofEvolutionMotion`

Paper: [Proposition 12.4 (Simple pendulum equation (ambient form))](/chapter-12/#paper-12-4).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.angular_equation" (lean := "AOCM.Pendulum.Parameters.angular_equation") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.angular_equation`

Paper: [Proposition 12.5 (Simple pendulum equation (angular coordinates))](/chapter-12/#paper-12-5).
:::

:::theorem "lean:AOCM.CircleKinematics.history_acceleration" (lean := "AOCM.CircleKinematics.history_acceleration") (autoDeps := true) (parent := "section-12")
`AOCM.CircleKinematics.history_acceleration`

Paper: [Proposition 12.5 (Simple pendulum equation (angular coordinates))](/chapter-12/#paper-12-5).
:::

:::theorem "lean:AOCM.CircleKinematics.projected_vertical" (lean := "AOCM.CircleKinematics.projected_vertical") (autoDeps := true) (parent := "section-12")
`AOCM.CircleKinematics.projected_vertical`

Paper: [Proposition 12.5 (Simple pendulum equation (angular coordinates))](/chapter-12/#paper-12-5).
:::

:::theorem "lean:AOCM.CircleKinematics.tangent_ne_zero" (lean := "AOCM.CircleKinematics.tangent_ne_zero") (autoDeps := true) (parent := "section-12")
`AOCM.CircleKinematics.tangent_ne_zero`

Paper: [Proposition 12.5 (Simple pendulum equation (angular coordinates))](/chapter-12/#paper-12-5).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.energy_conserved" (lean := "AOCM.Pendulum.Parameters.energy_conserved") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.energy_conserved`

Paper: [Proposition 12.6 (Mechanical-energy conservation (simple pendulum))](/chapter-12/#paper-12-6).
:::

:::theorem "lean:AOCM.ReferenceConnection.IsMetricCompatible.scaled" (lean := "AOCM.ReferenceConnection.IsMetricCompatible.scaled") (autoDeps := true) (parent := "section-12")
`AOCM.ReferenceConnection.IsMetricCompatible.scaled`

Paper: [Proposition 12.6 (Mechanical-energy conservation (simple pendulum))](/chapter-12/#paper-12-6).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.potential_timeDerivative" (lean := "AOCM.Pendulum.Parameters.potential_timeDerivative") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.potential_timeDerivative`

Paper: [Proposition 12.6 (Mechanical-energy conservation (simple pendulum))](/chapter-12/#paper-12-6).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.complete" (lean := "AOCM.Pendulum.Parameters.complete") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.complete`

Paper: [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Pendulum.projection_smooth" (lean := "AOCM.Pendulum.projection_smooth") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.projection_smooth`

Paper: [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Pendulum.compact_state_container" (lean := "AOCM.Pendulum.compact_state_container") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.compact_state_container`

Paper: [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.energy_surface_bounded" (lean := "AOCM.Pendulum.Parameters.energy_surface_bounded") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.energy_surface_bounded`

Paper: [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.maximal_interval_eq_top" (lean := "AOCM.Pendulum.Parameters.maximal_interval_eq_top") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.maximal_interval_eq_top`

Paper: [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.vertical_rest_motion" (lean := "AOCM.Pendulum.Parameters.vertical_rest_motion") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.vertical_rest_motion`

Paper: [Proposition 12.8 (Vertical rest motions (simple pendulum))](/chapter-12/#paper-12-8).
:::

:::theorem "lean:AOCM.Pendulum.Parameters.potential_strict_extrema" (lean := "AOCM.Pendulum.Parameters.potential_strict_extrema") (autoDeps := true) (parent := "section-12")
`AOCM.Pendulum.Parameters.potential_strict_extrema`

Paper: [Proposition 12.9 (Potential-energy extrema (simple pendulum))](/chapter-12/#paper-12-9).
:::

:::definition "lean:AOCM.QuadraticDragPendulum.mechanicalModel" (lean := "AOCM.QuadraticDragPendulum.mechanicalModel") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.mechanicalModel`

Paper: [Definition 12.10 (Quadratic-drag pendulum (Newtonian model))](/chapter-12/#paper-12-10).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.ambientApplied_regular" (lean := "AOCM.QuadraticDragPendulum.ambientApplied_regular") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.ambientApplied_regular`

Paper: [Definition 12.10 (Quadratic-drag pendulum (Newtonian model))](/chapter-12/#paper-12-10).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.angularRate_of_lift" (lean := "AOCM.QuadraticDragPendulum.angularRate_of_lift") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.angularRate_of_lift`

Paper: [Definition 12.10 (Quadratic-drag pendulum (Newtonian model))](/chapter-12/#paper-12-10).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.energy_eq" (lean := "AOCM.QuadraticDragPendulum.energy_eq") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.energy_eq`

Paper: [Proposition 12.11 (Mechanical-energy dissipation (quadratic-drag pendulum))](/chapter-12/#paper-12-11), [Proposition 12.13 (Absence of nonconstant periodic motion (quadratic-drag pendulum))](/chapter-12/#paper-12-13).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.energy_balance" (lean := "AOCM.QuadraticDragPendulum.energy_balance") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.energy_balance`

Paper: [Proposition 12.11 (Mechanical-energy dissipation (quadratic-drag pendulum))](/chapter-12/#paper-12-11), [Proposition 12.13 (Absence of nonconstant periodic motion (quadratic-drag pendulum))](/chapter-12/#paper-12-13).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.energy_rate_nonpos" (lean := "AOCM.QuadraticDragPendulum.energy_rate_nonpos") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.energy_rate_nonpos`

Paper: [Proposition 12.12 (Strict energy loss (quadratic-drag pendulum))](/chapter-12/#paper-12-12).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.energy_rate_eq_zero_iff" (lean := "AOCM.QuadraticDragPendulum.energy_rate_eq_zero_iff") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.energy_rate_eq_zero_iff`

Paper: [Proposition 12.12 (Strict energy loss (quadratic-drag pendulum))](/chapter-12/#paper-12-12).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.angularRate_eq_zero_iff" (lean := "AOCM.QuadraticDragPendulum.angularRate_eq_zero_iff") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.angularRate_eq_zero_iff`

Paper: [Proposition 12.13 (Absence of nonconstant periodic motion (quadratic-drag pendulum))](/chapter-12/#paper-12-13).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.powerLoss_eq_zero_iff" (lean := "AOCM.QuadraticDragPendulum.powerLoss_eq_zero_iff") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.powerLoss_eq_zero_iff`

Paper: [Proposition 12.13 (Absence of nonconstant periodic motion (quadratic-drag pendulum))](/chapter-12/#paper-12-13).
:::

:::theorem "lean:AOCM.QuadraticDragPendulum.configuration_constant_of_periodic_state" (lean := "AOCM.QuadraticDragPendulum.configuration_constant_of_periodic_state") (autoDeps := true) (parent := "section-12")
`AOCM.QuadraticDragPendulum.configuration_constant_of_periodic_state`

Paper: [Proposition 12.13 (Absence of nonconstant periodic motion (quadratic-drag pendulum))](/chapter-12/#paper-12-13).
:::

:::definition "lean:AOCM.Gravity.mechanicalModel" (lean := "AOCM.Gravity.mechanicalModel") (autoDeps := true) (parent := "section-12")
`AOCM.Gravity.mechanicalModel`

Paper: [Definition 12.14 (Prescribed gravitational field (Newtonian model))](/chapter-12/#paper-12-14).
:::

:::theorem "lean:AOCM.Gravity.force_regular" (lean := "AOCM.Gravity.force_regular") (autoDeps := true) (parent := "section-12")
`AOCM.Gravity.force_regular`

Paper: [Definition 12.14 (Prescribed gravitational field (Newtonian model))](/chapter-12/#paper-12-14).
:::

:::theorem "lean:AOCM.scalarDifferential_contMDiffAt_of_succ" (lean := "AOCM.scalarDifferential_contMDiffAt_of_succ") (autoDeps := true) (parent := "section-12")
`AOCM.scalarDifferential_contMDiffAt_of_succ`

Paper: [Definition 12.14 (Prescribed gravitational field (Newtonian model))](/chapter-12/#paper-12-14).
:::

:::theorem "lean:AOCM.Gravity.acceleration_equation" (lean := "AOCM.Gravity.acceleration_equation") (autoDeps := true) (parent := "section-12")
`AOCM.Gravity.acceleration_equation`

Paper: [Proposition 12.15 (Gravitational acceleration: passive-to-inertial mass ratio)](/chapter-12/#paper-12-15).
:::

:::theorem "lean:AOCM.Gravity.universality_iff_ratio" (lean := "AOCM.Gravity.universality_iff_ratio") (autoDeps := true) (parent := "section-12")
`AOCM.Gravity.universality_iff_ratio`

Paper: [Proposition 12.16 (Universality of free fall: mass-ratio criterion)](/chapter-12/#paper-12-16).
:::

:::definition "lean:AOCM.TwoBodyGravity.Parameters.mechanicalModel" (lean := "AOCM.TwoBodyGravity.Parameters.mechanicalModel") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.mechanicalModel`

Paper: [Definition 12.17 (Two-body gravitation (Newtonian model))](/chapter-12/#paper-12-17).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.mechanicalModel_force" (lean := "AOCM.TwoBodyGravity.Parameters.mechanicalModel_force") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.mechanicalModel_force`

Paper: [Definition 12.17 (Two-body gravitation (Newtonian model))](/chapter-12/#paper-12-17), [Proposition 12.18 (Newton's equations (two-body gravity))](/chapter-12/#paper-12-18).
:::

:::theorem "lean:AOCM.TwoBodyGravity.collisionFree_isOpen" (lean := "AOCM.TwoBodyGravity.collisionFree_isOpen") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.collisionFree_isOpen`

Paper: [Definition 12.17 (Two-body gravitation (Newtonian model))](/chapter-12/#paper-12-17).
:::

:::theorem "lean:AOCM.TwoBodyGravity.collisionFree_nonempty" (lean := "AOCM.TwoBodyGravity.collisionFree_nonempty") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.collisionFree_nonempty`

Paper: [Definition 12.17 (Two-body gravitation (Newtonian model))](/chapter-12/#paper-12-17).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.newton_equations" (lean := "AOCM.TwoBodyGravity.Parameters.newton_equations") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.newton_equations`

Paper: [Proposition 12.18 (Newton's equations (two-body gravity))](/chapter-12/#paper-12-18).
:::

:::theorem "lean:AOCM.TwoBodyGravity.conservativeForce_apply" (lean := "AOCM.TwoBodyGravity.conservativeForce_apply") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.conservativeForce_apply`

Paper: [Proposition 12.18 (Newton's equations (two-body gravity))](/chapter-12/#paper-12-18).
:::

:::theorem "lean:AOCM.TwoBodyGravity.potential_differential" (lean := "AOCM.TwoBodyGravity.potential_differential") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.potential_differential`

Paper: [Proposition 12.18 (Newton's equations (two-body gravity))](/chapter-12/#paper-12-18).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.lagrangian_formula" (lean := "AOCM.TwoBodyGravity.Parameters.lagrangian_formula") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.lagrangian_formula`

Paper: [Proposition 12.19 (Legendre transform (two-body gravity))](/chapter-12/#paper-12-19).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.lagrangian_momentum" (lean := "AOCM.TwoBodyGravity.Parameters.lagrangian_momentum") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.lagrangian_momentum`

Paper: [Proposition 12.19 (Legendre transform (two-body gravity))](/chapter-12/#paper-12-19).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.legendreDiffeomorph_apply" (lean := "AOCM.TwoBodyGravity.Parameters.legendreDiffeomorph_apply") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.legendreDiffeomorph_apply`

Paper: [Proposition 12.19 (Legendre transform (two-body gravity))](/chapter-12/#paper-12-19).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.hamiltonian_formula" (lean := "AOCM.TwoBodyGravity.Parameters.hamiltonian_formula") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.hamiltonian_formula`

Paper: [Proposition 12.20 (Hamiltonian (two-body gravity))](/chapter-12/#paper-12-20).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.stationary_iff_motion" (lean := "AOCM.TwoBodyGravity.Parameters.stationary_iff_motion") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.stationary_iff_motion`

Paper: [Proposition 12.21 (Motion correspondence (two-body gravity))](/chapter-12/#paper-12-21).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.motion_iff_hamiltonian" (lean := "AOCM.TwoBodyGravity.Parameters.motion_iff_hamiltonian") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.motion_iff_hamiltonian`

Paper: [Proposition 12.21 (Motion correspondence (two-body gravity))](/chapter-12/#paper-12-21).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.hamiltonian_reconstruct" (lean := "AOCM.TwoBodyGravity.Parameters.hamiltonian_reconstruct") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.hamiltonian_reconstruct`

Paper: [Proposition 12.21 (Motion correspondence (two-body gravity))](/chapter-12/#paper-12-21).
:::

:::theorem "lean:AOCM.TwoBodyGravity.potential_timeDerivative" (lean := "AOCM.TwoBodyGravity.potential_timeDerivative") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.potential_timeDerivative`

Paper: [Proposition 12.22 (Mechanical-energy conservation (two-body gravity))](/chapter-12/#paper-12-22).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.energy_formula" (lean := "AOCM.TwoBodyGravity.Parameters.energy_formula") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.energy_formula`

Paper: [Proposition 12.22 (Mechanical-energy conservation (two-body gravity))](/chapter-12/#paper-12-22).
:::

:::theorem "lean:AOCM.TwoBodyGravity.Parameters.energy_conserved" (lean := "AOCM.TwoBodyGravity.Parameters.energy_conserved") (autoDeps := true) (parent := "section-12")
`AOCM.TwoBodyGravity.Parameters.energy_conserved`

Paper: [Proposition 12.22 (Mechanical-energy conservation (two-body gravity))](/chapter-12/#paper-12-22).
:::

:::definition "lean:AOCM.RodForest.Geometry" (lean := "AOCM.RodForest.Geometry") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry`

Paper: [Definition 12.23 (Rooted rail–rod geometry)](/chapter-12/#paper-12-23).
:::

:::definition "lean:AOCM.RodForest.Geometry.equations" (lean := "AOCM.RodForest.Geometry.equations") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.equations`

Paper: [Definition 12.24 (Rail–rod constraint map)](/chapter-12/#paper-12-24).
:::

:::theorem "lean:AOCM.RodForest.Geometry.equations_eq_zero_iff" (lean := "AOCM.RodForest.Geometry.equations_eq_zero_iff") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.equations_eq_zero_iff`

Paper: [Definition 12.24 (Rail–rod constraint map)](/chapter-12/#paper-12-24).
:::

:::definition "lean:AOCM.RodForest.Geometry.scalarDerivative" (lean := "AOCM.RodForest.Geometry.scalarDerivative") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.scalarDerivative`

Paper: [Definition 12.24 (Rail–rod constraint map)](/chapter-12/#paper-12-24).
:::

:::theorem "lean:AOCM.RodForest.Geometry.equations_regular" (lean := "AOCM.RodForest.Geometry.equations_regular") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.equations_regular`

Paper: [Proposition 12.25 (Rod-forest constraint regularity)](/chapter-12/#paper-12-25).
:::

:::theorem "lean:AOCM.RodForest.Geometry.exists_configuration" (lean := "AOCM.RodForest.Geometry.exists_configuration") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.exists_configuration`

Paper: [Definition 12.26 (Rod-forest configuration manifold)](/chapter-12/#paper-12-26), [Definition 12.52 (Cart–pendulum configuration manifold)](/chapter-12/#paper-12-52).
:::

:::definition "lean:AOCM.RodForest.Geometry.configuration" (lean := "AOCM.RodForest.Geometry.configuration") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.configuration`

Paper: [Definition 12.26 (Rod-forest configuration manifold)](/chapter-12/#paper-12-26).
:::

:::definition "lean:AOCM.RodForest.Geometry.constraint" (lean := "AOCM.RodForest.Geometry.constraint") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.constraint`

Paper: [Definition 12.26 (Rod-forest configuration manifold)](/chapter-12/#paper-12-26).
:::

:::definition "lean:AOCM.RodForest.Geometry.constraintEquations" (lean := "AOCM.RodForest.Geometry.constraintEquations") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.constraintEquations`

Paper: [Definition 12.26 (Rod-forest configuration manifold)](/chapter-12/#paper-12-26).
:::

:::theorem "lean:AOCM.RodForest.Geometry.constraintEquations_function" (lean := "AOCM.RodForest.Geometry.constraintEquations_function") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.constraintEquations_function`

Paper: [Proposition 12.27 (Rod-forest tangent spaces)](/chapter-12/#paper-12-27).
:::

:::theorem "lean:AOCM.RodForest.Geometry.configuration_dim" (lean := "AOCM.RodForest.Geometry.configuration_dim") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.configuration_dim`

Paper: [Proposition 12.28 (Rod-forest degrees of freedom)](/chapter-12/#paper-12-28).
:::

:::definition "lean:AOCM.RodForest.MechanicalData" (lean := "AOCM.RodForest.MechanicalData") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData`

Paper: [Definition 12.29 (Rod-forest mechanical data)](/chapter-12/#paper-12-29).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.baseDomain" (lean := "AOCM.RodForest.MechanicalData.baseDomain") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.baseDomain`

Paper: [Definition 12.30 (Rod-forest evolution domain)](/chapter-12/#paper-12-30).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.domain" (lean := "AOCM.RodForest.MechanicalData.domain") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.domain`

Paper: [Definition 12.30 (Rod-forest evolution domain)](/chapter-12/#paper-12-30), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.admitted_nonempty" (lean := "AOCM.RodForest.MechanicalData.admitted_nonempty") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.admitted_nonempty`

Paper: [Definition 12.30 (Rod-forest evolution domain)](/chapter-12/#paper-12-30).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.ambientMetric" (lean := "AOCM.RodForest.MechanicalData.ambientMetric") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ambientMetric`

Paper: [Definition 12.31 (Rod forest (holonomic Newtonian model))](/chapter-12/#paper-12-31), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.ambientApplied" (lean := "AOCM.RodForest.MechanicalData.ambientApplied") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ambientApplied`

Paper: [Definition 12.31 (Rod forest (holonomic Newtonian model))](/chapter-12/#paper-12-31), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.mechanicalModel" (lean := "AOCM.RodForest.MechanicalData.mechanicalModel") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.mechanicalModel`

Paper: [Definition 12.31 (Rod forest (holonomic Newtonian model))](/chapter-12/#paper-12-31), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.potentialDecomposition" (lean := "AOCM.RodForest.MechanicalData.potentialDecomposition") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.potentialDecomposition`

Paper: [Definition 12.31 (Rod forest (holonomic Newtonian model))](/chapter-12/#paper-12-31).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.existsUnique_initialState" (lean := "AOCM.RodForest.MechanicalData.existsUnique_initialState") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.existsUnique_initialState`

Paper: [Proposition 12.32 (Rod-forest initial-state representation)](/chapter-12/#paper-12-32), [Theorem 12.33 (Rod-forest initial-value problem)](/chapter-12/#paper-12-33), [Proposition 12.58 (Cart–pendulum initial-value problem)](/chapter-12/#paper-12-58).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.unique_maximal_ideal_motion" (lean := "AOCM.RodForest.MechanicalData.unique_maximal_ideal_motion") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.unique_maximal_ideal_motion`

Paper: [Theorem 12.33 (Rod-forest initial-value problem)](/chapter-12/#paper-12-33), [Proposition 12.58 (Cart–pendulum initial-value problem)](/chapter-12/#paper-12-58).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.constraint_curvature" (lean := "AOCM.RodForest.MechanicalData.constraint_curvature") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.constraint_curvature`

Paper: [Proposition 12.34 (Rod-forest constraint Hessian)](/chapter-12/#paper-12-34).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.jacobian_second_derivative" (lean := "AOCM.RodForest.MechanicalData.jacobian_second_derivative") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.jacobian_second_derivative`

Paper: [Proposition 12.34 (Rod-forest constraint Hessian)](/chapter-12/#paper-12-34).
:::

:::theorem "lean:AOCM.RodForest.Geometry.exists_configuration_of_equations" (lean := "AOCM.RodForest.Geometry.exists_configuration_of_equations") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.Geometry.exists_configuration_of_equations`

Paper: [Proposition 12.35 (Rod-forest constraint Gram matrix)](/chapter-12/#paper-12-35).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.gram_positive" (lean := "AOCM.RodForest.MechanicalData.gram_positive") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.gram_positive`

Paper: [Proposition 12.35 (Rod-forest constraint Gram matrix)](/chapter-12/#paper-12-35).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.gram_cartesian" (lean := "AOCM.RodForest.MechanicalData.gram_cartesian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.gram_cartesian`

Paper: [Proposition 12.35 (Rod-forest constraint Gram matrix)](/chapter-12/#paper-12-35).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.multipliers" (lean := "AOCM.RodForest.MechanicalData.multipliers") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.multipliers`

Paper: [Definition 12.36 (Rod-forest reaction multipliers)](/chapter-12/#paper-12-36).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.multipliers_formula" (lean := "AOCM.RodForest.MechanicalData.multipliers_formula") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.multipliers_formula`

Paper: [Definition 12.36 (Rod-forest reaction multipliers)](/chapter-12/#paper-12-36).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.multipliers_cartesian" (lean := "AOCM.RodForest.MechanicalData.multipliers_cartesian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.multipliers_cartesian`

Paper: [Definition 12.36 (Rod-forest reaction multipliers)](/chapter-12/#paper-12-36).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.reaction_formula" (lean := "AOCM.RodForest.MechanicalData.reaction_formula") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.reaction_formula`

Paper: [Proposition 12.37 (Rod-forest reaction reconstruction)](/chapter-12/#paper-12-37), [Proposition 12.59 (Cart–pendulum reaction forces)](/chapter-12/#paper-12-59).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.reaction_cartesian" (lean := "AOCM.RodForest.MechanicalData.reaction_cartesian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.reaction_cartesian`

Paper: [Proposition 12.37 (Rod-forest reaction reconstruction)](/chapter-12/#paper-12-37).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.reaction_unique_cartesian" (lean := "AOCM.RodForest.MechanicalData.reaction_unique_cartesian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.reaction_unique_cartesian`

Paper: [Proposition 12.37 (Rod-forest reaction reconstruction)](/chapter-12/#paper-12-37).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.motion_iff_cartesian_newton" (lean := "AOCM.RodForest.MechanicalData.motion_iff_cartesian_newton") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.motion_iff_cartesian_newton`

Paper: [Proposition 12.38 (Rod-forest equations of motion)](/chapter-12/#paper-12-38).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.energy" (lean := "AOCM.RodForest.MechanicalData.energy") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.energy`

Paper: [Definition 12.39 (Rod-forest mechanical energy)](/chapter-12/#paper-12-39).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.energy_formula" (lean := "AOCM.RodForest.MechanicalData.energy_formula") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.energy_formula`

Paper: [Definition 12.39 (Rod-forest mechanical energy)](/chapter-12/#paper-12-39), [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.residual_power" (lean := "AOCM.RodForest.MechanicalData.residual_power") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.residual_power`

Paper: [Proposition 12.40 (Rod-forest energy balance)](/chapter-12/#paper-12-40).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.energy_balance_on_motion" (lean := "AOCM.RodForest.MechanicalData.energy_balance_on_motion") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.energy_balance_on_motion`

Paper: [Proposition 12.40 (Rod-forest energy balance)](/chapter-12/#paper-12-40), [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61), [Proposition 12.62 (Cart–pendulum dissipation)](/chapter-12/#paper-12-62).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.reaction_power_zero" (lean := "AOCM.RodForest.MechanicalData.reaction_power_zero") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.reaction_power_zero`

Paper: [Proposition 12.40 (Rod-forest energy balance)](/chapter-12/#paper-12-40), [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.work_balance" (lean := "AOCM.RodForest.MechanicalData.work_balance") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.work_balance`

Paper: [Proposition 12.41 (Rod-forest work balance)](/chapter-12/#paper-12-41).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.parameterWork_eq_ambient" (lean := "AOCM.RodForest.MechanicalData.parameterWork_eq_ambient") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.parameterWork_eq_ambient`

Paper: [Proposition 12.41 (Rod-forest work balance)](/chapter-12/#paper-12-41).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.net_work_le_parameter_of_energy_eq" (lean := "AOCM.RodForest.MechanicalData.net_work_le_parameter_of_energy_eq") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.net_work_le_parameter_of_energy_eq`

Paper: [Proposition 12.42 (Rod-forest passive cyclic work bound)](/chapter-12/#paper-12-42).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.equilibriumOn_iff_critical" (lean := "AOCM.RodForest.MechanicalData.equilibriumOn_iff_critical") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.equilibriumOn_iff_critical`

Paper: [Proposition 12.43 (Rod-forest rest criterion)](/chapter-12/#paper-12-43).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.residual" (lean := "AOCM.RodForest.MechanicalData.residual") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.residual`

Paper: [Definition 12.44 (Rod-forest residual force)](/chapter-12/#paper-12-44).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.ambientResidual" (lean := "AOCM.RodForest.MechanicalData.ambientResidual") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ambientResidual`

Paper: [Definition 12.44 (Rod-forest residual force)](/chapter-12/#paper-12-44).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.lagrangian" (lean := "AOCM.RodForest.MechanicalData.lagrangian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.lagrangian`

Paper: [Definition 12.45 (Rod-forest natural Lagrangian)](/chapter-12/#paper-12-45).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.hamiltonian" (lean := "AOCM.RodForest.MechanicalData.hamiltonian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.hamiltonian`

Paper: [Definition 12.46 (Rod-forest natural Hamiltonian)](/chapter-12/#paper-12-46).
:::

:::definition "lean:AOCM.Hamiltonian.IsForcedMotion" (lean := "AOCM.Hamiltonian.IsForcedMotion") (autoDeps := true) (parent := "section-12")
`AOCM.Hamiltonian.IsForcedMotion`

Paper: [Definition 12.47 (Forced Hamiltonian motion (rod forests))](/chapter-12/#paper-12-47).
:::

:::definition "lean:AOCM.Hamiltonian.forcedField" (lean := "AOCM.Hamiltonian.forcedField") (autoDeps := true) (parent := "section-12")
`AOCM.Hamiltonian.forcedField`

Paper: [Definition 12.47 (Forced Hamiltonian motion (rod forests))](/chapter-12/#paper-12-47).
:::

:::definition "lean:AOCM.Hamiltonian.externalWork" (lean := "AOCM.Hamiltonian.externalWork") (autoDeps := true) (parent := "section-12")
`AOCM.Hamiltonian.externalWork`

Paper: [Definition 12.47 (Forced Hamiltonian motion (rod forests))](/chapter-12/#paper-12-47).
:::

:::definition "lean:AOCM.Lagrangian.Branch.phaseForce" (lean := "AOCM.Lagrangian.Branch.phaseForce") (autoDeps := true) (parent := "section-12")
`AOCM.Lagrangian.Branch.phaseForce`

Paper: [Definition 12.47 (Forced Hamiltonian motion (rod forests))](/chapter-12/#paper-12-47).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.ideal_iff_forcedEulerLagrange" (lean := "AOCM.RodForest.MechanicalData.ideal_iff_forcedEulerLagrange") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ideal_iff_forcedEulerLagrange`

Paper: [Theorem 12.48 (Newtonian–Lagrangian–Hamiltonian correspondence (forced rod forests))](/chapter-12/#paper-12-48).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.ideal_iff_lagrangeDAlembert" (lean := "AOCM.RodForest.MechanicalData.ideal_iff_lagrangeDAlembert") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ideal_iff_lagrangeDAlembert`

Paper: [Theorem 12.48 (Newtonian–Lagrangian–Hamiltonian correspondence (forced rod forests))](/chapter-12/#paper-12-48).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.ideal_iff_forcedHamiltonian" (lean := "AOCM.RodForest.MechanicalData.ideal_iff_forcedHamiltonian") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ideal_iff_forcedHamiltonian`

Paper: [Theorem 12.48 (Newtonian–Lagrangian–Hamiltonian correspondence (forced rod forests))](/chapter-12/#paper-12-48), [Proposition 12.57 (Motion correspondence (cart–pendulum))](/chapter-12/#paper-12-57).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.forcedHamiltonian_reconstruct_unique" (lean := "AOCM.RodForest.MechanicalData.forcedHamiltonian_reconstruct_unique") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.forcedHamiltonian_reconstruct_unique`

Paper: [Proposition 12.49 (Forced phase-motion correspondence (rod forests))](/chapter-12/#paper-12-49).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.forcedHamiltonian_history_bijection" (lean := "AOCM.RodForest.MechanicalData.forcedHamiltonian_history_bijection") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.forcedHamiltonian_history_bijection`

Paper: [Proposition 12.49 (Forced phase-motion correspondence (rod forests))](/chapter-12/#paper-12-49).
:::

:::definition "lean:AOCM.CartChainBenchmark.Parameters" (lean := "AOCM.CartChainBenchmark.Parameters") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters`

Paper: [Definition 12.50 (Cart–pendulum parameter tuple)](/chapter-12/#paper-12-50).
:::

:::definition "lean:AOCM.CartChainBenchmark.forestGeometry" (lean := "AOCM.CartChainBenchmark.forestGeometry") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.forestGeometry`

Paper: [Definition 12.51 (Cart–pendulum geometry)](/chapter-12/#paper-12-51), [Definition 12.52 (Cart–pendulum configuration manifold)](/chapter-12/#paper-12-52).
:::

:::theorem "lean:AOCM.CartChainBenchmark.forestGeometry_equations" (lean := "AOCM.CartChainBenchmark.forestGeometry_equations") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.forestGeometry_equations`

Paper: [Definition 12.52 (Cart–pendulum configuration manifold)](/chapter-12/#paper-12-52), [Proposition 12.59 (Cart–pendulum reaction forces)](/chapter-12/#paper-12-59).
:::

:::theorem "lean:AOCM.CartChainBenchmark.forestGeometry_restingPosition" (lean := "AOCM.CartChainBenchmark.forestGeometry_restingPosition") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.forestGeometry_restingPosition`

Paper: [Definition 12.52 (Cart–pendulum configuration manifold)](/chapter-12/#paper-12-52), [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_dimension" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_dimension") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_dimension`

Paper: [Proposition 12.53 (Cart–pendulum degrees of freedom)](/chapter-12/#paper-12-53).
:::

:::definition "lean:AOCM.CartChainBenchmark.Parameters.potentialValue" (lean := "AOCM.CartChainBenchmark.Parameters.potentialValue") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.potentialValue`

Paper: [Definition 12.54 (Cart–pendulum potential)](/chapter-12/#paper-12-54).
:::

:::definition "lean:AOCM.CartChainBenchmark.Parameters.ambientPotential" (lean := "AOCM.CartChainBenchmark.Parameters.ambientPotential") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.ambientPotential`

Paper: [Definition 12.54 (Cart–pendulum potential)](/chapter-12/#paper-12-54).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.potentialValue_contDiffAt" (lean := "AOCM.CartChainBenchmark.Parameters.potentialValue_contDiffAt") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.potentialValue_contDiffAt`

Paper: [Definition 12.54 (Cart–pendulum potential)](/chapter-12/#paper-12-54), [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55).
:::

:::definition "lean:AOCM.CartChainBenchmark.Parameters.forestData" (lean := "AOCM.CartChainBenchmark.Parameters.forestData") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::theorem "lean:AOCM.CartChainBenchmark.collisionFree_isOpen" (lean := "AOCM.CartChainBenchmark.collisionFree_isOpen") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.collisionFree_isOpen`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.restingPosition_collisionFree" (lean := "AOCM.CartChainBenchmark.Parameters.restingPosition_collisionFree") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.restingPosition_collisionFree`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55).
:::

:::theorem "lean:AOCM.Particles.harmonicDrive_onStates_smooth" (lean := "AOCM.Particles.harmonicDrive_onStates_smooth") (autoDeps := true) (parent := "section-12")
`AOCM.Particles.harmonicDrive_onStates_smooth`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_equations" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_equations") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_equations`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55), [Proposition 12.58 (Cart–pendulum initial-value problem)](/chapter-12/#paper-12-58).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_applied" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_applied") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_applied`

Paper: [Definition 12.55 (Cart–pendulum mechanical data)](/chapter-12/#paper-12-55), [Definition 12.56 (Cart–pendulum (holonomic Newtonian model))](/chapter-12/#paper-12-56).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.ideal_iff_evolution" (lean := "AOCM.RodForest.MechanicalData.ideal_iff_evolution") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.ideal_iff_evolution`

Paper: [Proposition 12.57 (Motion correspondence (cart–pendulum))](/chapter-12/#paper-12-57).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.rail_reaction_work" (lean := "AOCM.RodForest.MechanicalData.rail_reaction_work") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.rail_reaction_work`

Paper: [Proposition 12.59 (Cart–pendulum reaction forces)](/chapter-12/#paper-12-59).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.rod_reaction_work" (lean := "AOCM.RodForest.MechanicalData.rod_reaction_work") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.rod_reaction_work`

Paper: [Proposition 12.59 (Cart–pendulum reaction forces)](/chapter-12/#paper-12-59).
:::

:::theorem "lean:AOCM.CartChainBenchmark.forestGeometry_link" (lean := "AOCM.CartChainBenchmark.forestGeometry_link") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.forestGeometry_link`

Paper: [Proposition 12.59 (Cart–pendulum reaction forces)](/chapter-12/#paper-12-59).
:::

:::definition "lean:AOCM.RodForest.MechanicalData.tension" (lean := "AOCM.RodForest.MechanicalData.tension") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.tension`

Paper: [Definition 12.60 (Cart–pendulum rod tension)](/chapter-12/#paper-12-60).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.rodForce_eq_tension" (lean := "AOCM.RodForest.MechanicalData.rodForce_eq_tension") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.rodForce_eq_tension`

Paper: [Definition 12.60 (Cart–pendulum rod tension)](/chapter-12/#paper-12-60).
:::

:::theorem "lean:AOCM.Cartesian.potentialOfConfiguration_timeDerivative" (lean := "AOCM.Cartesian.potentialOfConfiguration_timeDerivative") (autoDeps := true) (parent := "section-12")
`AOCM.Cartesian.potentialOfConfiguration_timeDerivative`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61), [Proposition 12.62 (Cart–pendulum dissipation)](/chapter-12/#paper-12-62), [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::

:::theorem "lean:AOCM.Particles.harmonicDrive_power" (lean := "AOCM.Particles.harmonicDrive_power") (autoDeps := true) (parent := "section-12")
`AOCM.Particles.harmonicDrive_power`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61), [Proposition 12.62 (Cart–pendulum dissipation)](/chapter-12/#paper-12-62), [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_balance" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_energy_balance") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_energy_balance`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_energy") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_energy`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_potential_timeDerivative" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_potential_timeDerivative") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_potential_timeDerivative`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_drive_power" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_drive_power") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_drive_power`

Paper: [Proposition 12.61 (Cart–pendulum energy balance)](/chapter-12/#paper-12-61).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.energy_rate_nonpos" (lean := "AOCM.RodForest.MechanicalData.energy_rate_nonpos") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.energy_rate_nonpos`

Paper: [Proposition 12.62 (Cart–pendulum dissipation)](/chapter-12/#paper-12-62).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_rate_nonpos" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_energy_rate_nonpos") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_energy_rate_nonpos`

Paper: [Proposition 12.62 (Cart–pendulum dissipation)](/chapter-12/#paper-12-62).
:::

:::theorem "lean:AOCM.RodForest.MechanicalData.energy_conserved" (lean := "AOCM.RodForest.MechanicalData.energy_conserved") (autoDeps := true) (parent := "section-12")
`AOCM.RodForest.MechanicalData.energy_conserved`

Paper: [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::

:::theorem "lean:AOCM.SecondOrderField.firstIntegral_iff_constant_on_motions" (lean := "AOCM.SecondOrderField.firstIntegral_iff_constant_on_motions") (autoDeps := true) (parent := "section-12")
`AOCM.SecondOrderField.firstIntegral_iff_constant_on_motions`

Paper: [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::

:::theorem "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_constant" (lean := "AOCM.CartChainBenchmark.Parameters.forestData_energy_constant") (autoDeps := true) (parent := "section-12")
`AOCM.CartChainBenchmark.Parameters.forestData_energy_constant`

Paper: [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::
