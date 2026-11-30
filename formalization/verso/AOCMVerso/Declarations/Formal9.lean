import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "9. Lagrangian Mechanics and Correspondences" =>
%%%
tag := "formal-9"
number := false
%%%

:::group "section-9"
Lagrangian Mechanics and Correspondences
:::

:::definition "lean:AOCM.Lagrangian" (lean := "AOCM.Lagrangian") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian`

Paper: [Definition 9.1 (Lagrangian)](/chapter-9/#paper-9-1).
:::

:::definition "lean:AOCM.Lagrangian.momentum" (lean := "AOCM.Lagrangian.momentum") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.momentum`

Paper: [Definition 9.2 (Canonical momentum)](/chapter-9/#paper-9-2).
:::

:::definition "lean:AOCM.Lagrangian.velocityHessian" (lean := "AOCM.Lagrangian.velocityHessian") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.velocityHessian`

Paper: [Definition 9.3 (Velocity Hessian)](/chapter-9/#paper-9-3).
:::

:::theorem "lean:AOCM.Lagrangian.velocityHessian_symmetric" (lean := "AOCM.Lagrangian.velocityHessian_symmetric") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.velocityHessian_symmetric`

Paper: [Definition 9.3 (Velocity Hessian)](/chapter-9/#paper-9-3).
:::

:::definition "lean:AOCM.Lagrangian.IsRegular" (lean := "AOCM.Lagrangian.IsRegular") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.IsRegular`

Paper: [Definition 9.4 (Regular Lagrangian)](/chapter-9/#paper-9-4).
:::

:::definition "lean:AOCM.Lagrangian.IsSingular" (lean := "AOCM.Lagrangian.IsSingular") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.IsSingular`

Paper: [Definition 9.5 (Singular Lagrangian)](/chapter-9/#paper-9-5).
:::

:::definition "lean:AOCM.Lagrangian.action" (lean := "AOCM.Lagrangian.action") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.action`

Paper: [Definition 9.6 (Action functional)](/chapter-9/#paper-9-6).
:::

:::definition "lean:AOCM.Lagrangian.Variation" (lean := "AOCM.Lagrangian.Variation") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation`

Paper: [Definition 9.7 (Admissible fixed-endpoint variation)](/chapter-9/#paper-9-7).
:::

:::definition "lean:AOCM.Lagrangian.IsStationary" (lean := "AOCM.Lagrangian.IsStationary") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.IsStationary`

Paper: [Definition 9.8 (Stationary-action history)](/chapter-9/#paper-9-8).
:::

:::definition "lean:AOCM.LagrangianPrinciple" (lean := "AOCM.LagrangianPrinciple") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianPrinciple`

Paper: [Definition 9.9 (Lagrangian principle: Hamilton's principle (fixed endpoints))](/chapter-9/#paper-9-9).
:::

:::definition "lean:AOCM.LagrangianModel" (lean := "AOCM.LagrangianModel") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel`

Paper: [Definition 9.10 (Lagrangian model)](/chapter-9/#paper-9-10).
:::

:::definition "lean:AOCM.LagrangianModel.IsMotion" (lean := "AOCM.LagrangianModel.IsMotion") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.IsMotion`

Paper: [Definition 9.10 (Lagrangian model)](/chapter-9/#paper-9-10), [Definition 9.11 (Lagrangian motion)](/chapter-9/#paper-9-11).
:::

:::definition "lean:AOCM.LagrangianModel.Motion" (lean := "AOCM.LagrangianModel.Motion") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.Motion`

Paper: [Definition 9.11 (Lagrangian motion)](/chapter-9/#paper-9-11).
:::

:::theorem "lean:AOCM.Lagrangian.stationary_iff_eulerLagrange" (lean := "AOCM.Lagrangian.stationary_iff_eulerLagrange") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.stationary_iff_eulerLagrange`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.stateMap_contMDiffOn" (lean := "AOCM.Lagrangian.Variation.stateMap_contMDiffOn") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.stateMap_contMDiffOn`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.integrand_contDiffAt" (lean := "AOCM.Lagrangian.Variation.integrand_contDiffAt") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.integrand_contDiffAt`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.action_hasDerivAt" (lean := "AOCM.Lagrangian.Variation.action_hasDerivAt") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.action_hasDerivAt`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.action_deriv_inChart" (lean := "AOCM.Lagrangian.Variation.action_deriv_inChart") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.action_deriv_inChart`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.parameterVector_endpoint" (lean := "AOCM.Lagrangian.Variation.parameterVector_endpoint") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.parameterVector_endpoint`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.isStationary_iff_integral_firstVariation" (lean := "AOCM.Lagrangian.isStationary_iff_integral_firstVariation") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.isStationary_iff_integral_firstVariation`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.stationary_of_eulerLagrange" (lean := "AOCM.Lagrangian.stationary_of_eulerLagrange") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.stationary_of_eulerLagrange`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.initial_stateMap" (lean := "AOCM.Lagrangian.Variation.initial_stateMap") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.initial_stateMap`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.initial_momentum_rate" (lean := "AOCM.Lagrangian.Variation.initial_momentum_rate") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.initial_momentum_rate`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.firstVariation_eq_pairing_rate" (lean := "AOCM.Lagrangian.Variation.firstVariation_eq_pairing_rate") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.firstVariation_eq_pairing_rate`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.action_deriv_eq_zero_of_eulerLagrange" (lean := "AOCM.Lagrangian.Variation.action_deriv_eq_zero_of_eulerLagrange") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.action_deriv_eq_zero_of_eulerLagrange`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.exists_coordinatePerturbation" (lean := "AOCM.Lagrangian.Variation.exists_coordinatePerturbation") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.exists_coordinatePerturbation`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.Variation.exists_prescribed_coordinate_variation" (lean := "AOCM.Lagrangian.Variation.exists_prescribed_coordinate_variation") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.Variation.exists_prescribed_coordinate_variation`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.integral_coordinate_variation_eq_zero" (lean := "AOCM.Lagrangian.integral_coordinate_variation_eq_zero") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.integral_coordinate_variation_eq_zero`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.eulerLagrange_of_stationary" (lean := "AOCM.Lagrangian.eulerLagrange_of_stationary") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.eulerLagrange_of_stationary`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.integral_component_variation_eq_zero" (lean := "AOCM.Lagrangian.integral_component_variation_eq_zero") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.integral_component_variation_eq_zero`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.partialV_scalarDeriv_eq_deriv_history" (lean := "AOCM.Lagrangian.partialV_scalarDeriv_eq_deriv_history") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.partialV_scalarDeriv_eq_deriv_history`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.eq_zero_of_integral_polynomial_tests" (lean := "AOCM.eq_zero_of_integral_polynomial_tests") (autoDeps := true) (parent := "section-9")
`AOCM.eq_zero_of_integral_polynomial_tests`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.deriv_eq_of_integral_variations" (lean := "AOCM.deriv_eq_of_integral_variations") (autoDeps := true) (parent := "section-9")
`AOCM.deriv_eq_of_integral_variations`

Paper: [Theorem 9.12 (Hamilton's principle: Euler–Lagrange criterion)](/chapter-9/#paper-9-12).
:::

:::theorem "lean:AOCM.Lagrangian.dynamics_stationary" (lean := "AOCM.Lagrangian.dynamics_stationary") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.dynamics_stationary`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.dynamics_coordinate" (lean := "AOCM.Lagrangian.dynamics_coordinate") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.dynamics_coordinate`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.regularAcceleration_contDiffAt" (lean := "AOCM.Lagrangian.regularAcceleration_contDiffAt") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.regularAcceleration_contDiffAt`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.coordinateEulerLagrange_iff_regularAcceleration" (lean := "AOCM.Lagrangian.coordinateEulerLagrange_iff_regularAcceleration") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.coordinateEulerLagrange_iff_regularAcceleration`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.eulerLagrangeResidual_transition" (lean := "AOCM.Lagrangian.eulerLagrangeResidual_transition") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.eulerLagrangeResidual_transition`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.regularFieldInChart_eq" (lean := "AOCM.Lagrangian.regularFieldInChart_eq") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.regularFieldInChart_eq`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.regularField_contMDiff" (lean := "AOCM.Lagrangian.regularField_contMDiff") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.regularField_contMDiff`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.regularLaw_motion_iff_stationary" (lean := "AOCM.Lagrangian.regularLaw_motion_iff_stationary") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.regularLaw_motion_iff_stationary`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.dynamics_eq_regularLaw" (lean := "AOCM.Lagrangian.dynamics_eq_regularLaw") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.dynamics_eq_regularLaw`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.existsUnique_coordinate_dynamics" (lean := "AOCM.Lagrangian.existsUnique_coordinate_dynamics") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.existsUnique_coordinate_dynamics`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.Lagrangian.eq_dynamics_of_coordinate" (lean := "AOCM.Lagrangian.eq_dynamics_of_coordinate") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.eq_dynamics_of_coordinate`

Paper: [Proposition 9.13 (Regular Lagrangian evolution field)](/chapter-9/#paper-9-13).
:::

:::theorem "lean:AOCM.LagrangianModel.toEvolutionModel_motion_iff" (lean := "AOCM.LagrangianModel.toEvolutionModel_motion_iff") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.toEvolutionModel_motion_iff`

Paper: [Theorem 9.14 (Lagrangian realization (regular))](/chapter-9/#paper-9-14).
:::

:::theorem "lean:AOCM.LagrangianModel.realizes" (lean := "AOCM.LagrangianModel.realizes") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.realizes`

Paper: [Theorem 9.14 (Lagrangian realization (regular))](/chapter-9/#paper-9-14).
:::

:::theorem "lean:AOCM.LagrangianModel.realizesModel" (lean := "AOCM.LagrangianModel.realizesModel") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.realizesModel`

Paper: [Theorem 9.14 (Lagrangian realization (regular))](/chapter-9/#paper-9-14).
:::

:::theorem "lean:AOCM.LagrangianModel.realization_unique" (lean := "AOCM.LagrangianModel.realization_unique") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.realization_unique`

Paper: [Theorem 9.14 (Lagrangian realization (regular))](/chapter-9/#paper-9-14).
:::

:::theorem "lean:AOCM.LagrangianModel.existsUnique_realization" (lean := "AOCM.LagrangianModel.existsUnique_realization") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.existsUnique_realization`

Paper: [Theorem 9.14 (Lagrangian realization (regular))](/chapter-9/#paper-9-14).
:::

:::definition "lean:AOCM.LagrangianModel.toEvolutionModel" (lean := "AOCM.LagrangianModel.toEvolutionModel") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.toEvolutionModel`

Paper: [Definition 9.15 (Associated evolution model (regular Lagrangian))](/chapter-9/#paper-9-15).
:::

:::theorem "lean:AOCM.LagrangianModel.toEvolutionModel_isSecondOrder" (lean := "AOCM.LagrangianModel.toEvolutionModel_isSecondOrder") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.toEvolutionModel_isSecondOrder`

Paper: [Definition 9.15 (Associated evolution model (regular Lagrangian))](/chapter-9/#paper-9-15).
:::

:::theorem "lean:AOCM.LagrangianModel.toEvolutionModel_field" (lean := "AOCM.LagrangianModel.toEvolutionModel_field") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.toEvolutionModel_field`

Paper: [Definition 9.15 (Associated evolution model (regular Lagrangian))](/chapter-9/#paper-9-15).
:::

:::theorem "lean:AOCM.LagrangianModel.motionEquiv_bijective" (lean := "AOCM.LagrangianModel.motionEquiv_bijective") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.motionEquiv_bijective`

Paper: [Proposition 9.16 (Lagrangian–evolution motion correspondence)](/chapter-9/#paper-9-16).
:::

:::theorem "lean:AOCM.LagrangianModel.motionEquiv_curve" (lean := "AOCM.LagrangianModel.motionEquiv_curve") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.motionEquiv_curve`

Paper: [Proposition 9.16 (Lagrangian–evolution motion correspondence)](/chapter-9/#paper-9-16).
:::

:::theorem "lean:AOCM.LagrangianModel.motionEquiv_isMaximal_iff" (lean := "AOCM.LagrangianModel.motionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.motionEquiv_isMaximal_iff`

Paper: [Proposition 9.17 (Maximality under Lagrangian realization)](/chapter-9/#paper-9-17).
:::

:::theorem "lean:AOCM.LagrangianModel.motionEquiv_extends_iff" (lean := "AOCM.LagrangianModel.motionEquiv_extends_iff") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.motionEquiv_extends_iff`

Paper: [Proposition 9.17 (Maximality under Lagrangian realization)](/chapter-9/#paper-9-17).
:::

:::theorem "lean:AOCM.LagrangianModel.motionEquiv_restrict" (lean := "AOCM.LagrangianModel.motionEquiv_restrict") (autoDeps := true) (parent := "section-9")
`AOCM.LagrangianModel.motionEquiv_restrict`

Paper: [Proposition 9.17 (Maximality under Lagrangian realization)](/chapter-9/#paper-9-17).
:::

:::theorem "lean:AOCM.VariationalExamples.singular_unique_history" (lean := "AOCM.VariationalExamples.singular_unique_history") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.singular_unique_history`

Paper: [Example (Singular Lagrangian: obstruction to full-domain realization)](/chapter-9/#paper-9-ex1).
:::

:::theorem "lean:AOCM.VariationalExamples.singularLagrangian_hessian" (lean := "AOCM.VariationalExamples.singularLagrangian_hessian") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.singularLagrangian_hessian`

Paper: [Example (Singular Lagrangian: obstruction to full-domain realization)](/chapter-9/#paper-9-ex1).
:::

:::theorem "lean:AOCM.VariationalExamples.singularLagrangian_stationary" (lean := "AOCM.VariationalExamples.singularLagrangian_stationary") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.singularLagrangian_stationary`

Paper: [Example (Singular Lagrangian: obstruction to full-domain realization)](/chapter-9/#paper-9-ex1).
:::

:::theorem "lean:AOCM.Lagrangian.stationary_iff_eulerLagrange_chart" (lean := "AOCM.Lagrangian.stationary_iff_eulerLagrange_chart") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.stationary_iff_eulerLagrange_chart`

Paper: [Example (Singular Lagrangian: obstruction to full-domain realization)](/chapter-9/#paper-9-ex1).
:::

:::theorem "lean:AOCM.VariationalExamples.singularModel_not_realizes" (lean := "AOCM.VariationalExamples.singularModel_not_realizes") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.singularModel_not_realizes`

Paper: [Example (Singular Lagrangian: obstruction to full-domain realization)](/chapter-9/#paper-9-ex1).
:::

:::definition "lean:AOCM.MassMetric.naturalLagrangianOn" (lean := "AOCM.MassMetric.naturalLagrangianOn") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalLagrangianOn`

Paper: [Definition 9.18 (Natural Lagrangian)](/chapter-9/#paper-9-18).
:::

:::theorem "lean:AOCM.MassMetric.naturalLagrangianOn_restrict_full" (lean := "AOCM.MassMetric.naturalLagrangianOn_restrict_full") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalLagrangianOn_restrict_full`

Paper: [Definition 9.18 (Natural Lagrangian)](/chapter-9/#paper-9-18).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_velocityHessian" (lean := "AOCM.MassMetric.naturalOn_velocityHessian") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_velocityHessian`

Paper: [Proposition 9.19 (Regularity of a natural Lagrangian)](/chapter-9/#paper-9-19).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_regular" (lean := "AOCM.MassMetric.naturalOn_regular") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_regular`

Paper: [Proposition 9.19 (Regularity of a natural Lagrangian)](/chapter-9/#paper-9-19).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_stationary_iff_Newton" (lean := "AOCM.MassMetric.naturalOn_stationary_iff_Newton") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_stationary_iff_Newton`

Paper: [Theorem 9.20 (Newtonian–Lagrangian correspondence (natural systems))](/chapter-9/#paper-9-20).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_motion_iff" (lean := "AOCM.MassMetric.naturalOn_motion_iff") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_motion_iff`

Paper: [Theorem 9.20 (Newtonian–Lagrangian correspondence (natural systems))](/chapter-9/#paper-9-20).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_evolutionModel_eq" (lean := "AOCM.MassMetric.naturalOn_evolutionModel_eq") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_evolutionModel_eq`

Paper: [Proposition 9.21 (Natural systems: equality of evolution models)](/chapter-9/#paper-9-21).
:::

:::definition "lean:AOCM.Lagrangian.IsCyclic" (lean := "AOCM.Lagrangian.IsCyclic") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.IsCyclic`

Paper: [Definition 9.22 (Cyclic coordinate)](/chapter-9/#paper-9-22).
:::

:::theorem "lean:AOCM.Lagrangian.cyclic_momentum_constant" (lean := "AOCM.Lagrangian.cyclic_momentum_constant") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.cyclic_momentum_constant`

Paper: [Proposition 9.23 (Cyclic coordinate: conserved canonical momentum)](/chapter-9/#paper-9-23).
:::

:::theorem "lean:AOCM.Lagrangian.momentum_coordinateVector" (lean := "AOCM.Lagrangian.momentum_coordinateVector") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.momentum_coordinateVector`

Paper: [Proposition 9.23 (Cyclic coordinate: conserved canonical momentum)](/chapter-9/#paper-9-23).
:::

:::theorem "lean:AOCM.Lagrangian.cyclic_momentum_constantOn" (lean := "AOCM.Lagrangian.cyclic_momentum_constantOn") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.cyclic_momentum_constantOn`

Paper: [Proposition 9.23 (Cyclic coordinate: conserved canonical momentum)](/chapter-9/#paper-9-23).
:::

:::definition "lean:AOCM.Lagrangian.energy" (lean := "AOCM.Lagrangian.energy") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.energy`

Paper: [Definition 9.24 (Lagrangian energy)](/chapter-9/#paper-9-24).
:::

:::theorem "lean:AOCM.Lagrangian.energy_balance" (lean := "AOCM.Lagrangian.energy_balance") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.energy_balance`

Paper: [Proposition 9.25 (Lagrangian-energy balance)](/chapter-9/#paper-9-25).
:::

:::theorem "lean:AOCM.Lagrangian.energy_inChart" (lean := "AOCM.Lagrangian.energy_inChart") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.energy_inChart`

Paper: [Proposition 9.25 (Lagrangian-energy balance)](/chapter-9/#paper-9-25).
:::

:::theorem "lean:AOCM.Lagrangian.timeDerivative_inChart" (lean := "AOCM.Lagrangian.timeDerivative_inChart") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.timeDerivative_inChart`

Paper: [Proposition 9.25 (Lagrangian-energy balance)](/chapter-9/#paper-9-25).
:::

:::theorem "lean:AOCM.Lagrangian.coordinateMomentum_history_rate" (lean := "AOCM.Lagrangian.coordinateMomentum_history_rate") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.coordinateMomentum_history_rate`

Paper: [Proposition 9.25 (Lagrangian-energy balance)](/chapter-9/#paper-9-25).
:::

:::theorem "lean:AOCM.ConfigurationChart.extendedStateHistory_deriv_components" (lean := "AOCM.ConfigurationChart.extendedStateHistory_deriv_components") (autoDeps := true) (parent := "section-9")
`AOCM.ConfigurationChart.extendedStateHistory_deriv_components`

Paper: [Proposition 9.25 (Lagrangian-energy balance)](/chapter-9/#paper-9-25).
:::

:::theorem "lean:AOCM.MassMetric.naturalOn_energy" (lean := "AOCM.MassMetric.naturalOn_energy") (autoDeps := true) (parent := "section-9")
`AOCM.MassMetric.naturalOn_energy`

Paper: [Proposition 9.26 (Natural Lagrangian energy: mechanical energy)](/chapter-9/#paper-9-26), [Proposition 10.31 (Energy identification for natural systems)](/chapter-10/#paper-10-31).
:::

:::theorem "lean:AOCM.VariationalExamples.caldirola_kanai" (lean := "AOCM.VariationalExamples.caldirola_kanai") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.caldirola_kanai`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2), [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.lagrangian_apply" (lean := "AOCM.VariationalExamples.CaldirolaKanai.lagrangian_apply") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.lagrangian_apply`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.momentum" (lean := "AOCM.VariationalExamples.CaldirolaKanai.momentum") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.momentum`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.hessian" (lean := "AOCM.VariationalExamples.CaldirolaKanai.hessian") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.hessian`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.regular" (lean := "AOCM.VariationalExamples.CaldirolaKanai.regular") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.regular`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.energy" (lean := "AOCM.VariationalExamples.CaldirolaKanai.energy") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.energy`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.stationary" (lean := "AOCM.VariationalExamples.CaldirolaKanai.stationary") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.stationary`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.mechanicalEnergy_decay" (lean := "AOCM.VariationalExamples.CaldirolaKanai.mechanicalEnergy_decay") (autoDeps := true) (parent := "section-9")
`AOCM.VariationalExamples.CaldirolaKanai.mechanicalEnergy_decay`

Paper: [Example (Caldirola–Kanai oscillator: energy distinctions)](/chapter-9/#paper-9-ex2).
:::

:::theorem "lean:AOCM.Lagrangian.boundary_stationary" (lean := "AOCM.Lagrangian.boundary_stationary") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.boundary_stationary`

Paper: [Proposition 9.27 (Lagrangian boundary-term freedom)](/chapter-9/#paper-9-27).
:::

:::theorem "lean:AOCM.Lagrangian.boundary_momentum" (lean := "AOCM.Lagrangian.boundary_momentum") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.boundary_momentum`

Paper: [Proposition 9.28 (Lagrangian boundary term: canonical momentum)](/chapter-9/#paper-9-28).
:::

:::theorem "lean:AOCM.Lagrangian.boundary_velocityHessian" (lean := "AOCM.Lagrangian.boundary_velocityHessian") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.boundary_velocityHessian`

Paper: [Proposition 9.29 (Lagrangian boundary term: velocity Hessian)](/chapter-9/#paper-9-29).
:::

:::theorem "lean:AOCM.Lagrangian.boundary_energy" (lean := "AOCM.Lagrangian.boundary_energy") (autoDeps := true) (parent := "section-9")
`AOCM.Lagrangian.boundary_energy`

Paper: [Proposition 9.30 (Lagrangian boundary term: energy)](/chapter-9/#paper-9-30).
:::
