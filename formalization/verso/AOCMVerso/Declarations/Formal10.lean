import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "10. Cotangent Hamiltonian Mechanics and Correspondences" =>
%%%
tag := "formal-10"
number := false
%%%

:::group "section-10"
Cotangent Hamiltonian Mechanics and Correspondences
:::

:::definition "lean:AOCM.ConfigurationManifold.PhaseSpace" (lean := "AOCM.ConfigurationManifold.PhaseSpace") (autoDeps := true) (parent := "section-10")
`AOCM.ConfigurationManifold.PhaseSpace`

Paper: [Definition 10.1 (Cotangent phase space)](/chapter-10/#paper-10-1).
:::

:::definition "lean:AOCM.ConfigurationManifold.phaseProjection" (lean := "AOCM.ConfigurationManifold.phaseProjection") (autoDeps := true) (parent := "section-10")
`AOCM.ConfigurationManifold.phaseProjection`

Paper: [Definition 10.2 (Cotangent projection)](/chapter-10/#paper-10-2).
:::

:::definition "lean:AOCM.ConfigurationChart.cotangentChart" (lean := "AOCM.ConfigurationChart.cotangentChart") (autoDeps := true) (parent := "section-10")
`AOCM.ConfigurationChart.cotangentChart`

Paper: [Definition 10.3 (Induced cotangent coordinates)](/chapter-10/#paper-10-3).
:::

:::theorem "lean:AOCM.ConfigurationChart.cotangentChart_spec" (lean := "AOCM.ConfigurationChart.cotangentChart_spec") (autoDeps := true) (parent := "section-10")
`AOCM.ConfigurationChart.cotangentChart_spec`

Paper: [Definition 10.3 (Induced cotangent coordinates)](/chapter-10/#paper-10-3).
:::

:::definition "lean:AOCM.Canonical.liouville" (lean := "AOCM.Canonical.liouville") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.liouville`

Paper: [Definition 10.4 (Liouville one-form)](/chapter-10/#paper-10-4).
:::

:::definition "lean:AOCM.Canonical.form" (lean := "AOCM.Canonical.form") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.form`

Paper: [Definition 10.5 (Canonical two-form)](/chapter-10/#paper-10-5).
:::

:::theorem "lean:AOCM.Canonical.form_chart_independent" (lean := "AOCM.Canonical.form_chart_independent") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.form_chart_independent`

Paper: [Definition 10.5 (Canonical two-form)](/chapter-10/#paper-10-5).
:::

:::theorem "lean:AOCM.Canonical.coordinate_form" (lean := "AOCM.Canonical.coordinate_form") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.coordinate_form`

Paper: [Proposition 10.6 (Canonical two-form (cotangent coordinates))](/chapter-10/#paper-10-6).
:::

:::theorem "lean:AOCM.Canonical.formInChart_apply" (lean := "AOCM.Canonical.formInChart_apply") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.formInChart_apply`

Paper: [Proposition 10.6 (Canonical two-form (cotangent coordinates))](/chapter-10/#paper-10-6).
:::

:::theorem "lean:AOCM.Canonical.closed" (lean := "AOCM.Canonical.closed") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.closed`

Paper: [Proposition 10.7 (Canonical symplectic structure)](/chapter-10/#paper-10-7).
:::

:::theorem "lean:AOCM.Canonical.nondegenerate" (lean := "AOCM.Canonical.nondegenerate") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.nondegenerate`

Paper: [Proposition 10.7 (Canonical symplectic structure)](/chapter-10/#paper-10-7).
:::

:::theorem "lean:AOCM.Canonical.alternating" (lean := "AOCM.Canonical.alternating") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.alternating`

Paper: [Proposition 10.7 (Canonical symplectic structure)](/chapter-10/#paper-10-7).
:::

:::theorem "lean:AOCM.Canonical.form_smooth" (lean := "AOCM.Canonical.form_smooth") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.form_smooth`

Paper: [Proposition 10.7 (Canonical symplectic structure)](/chapter-10/#paper-10-7).
:::

:::theorem "lean:AOCM.Canonical.form_regular" (lean := "AOCM.Canonical.form_regular") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.form_regular`

Paper: [Proposition 10.7 (Canonical symplectic structure)](/chapter-10/#paper-10-7).
:::

:::definition "lean:AOCM.Hamiltonian" (lean := "AOCM.Hamiltonian") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian`

Paper: [Definition 10.8 (Hamiltonian)](/chapter-10/#paper-10-8).
:::

:::definition "lean:AOCM.PhaseDomain" (lean := "AOCM.PhaseDomain") (autoDeps := true) (parent := "section-10")
`AOCM.PhaseDomain`

Paper: [Definition 10.8 (Hamiltonian)](/chapter-10/#paper-10-8).
:::

:::definition "lean:AOCM.Hamiltonian.AdmissibleHistory" (lean := "AOCM.Hamiltonian.AdmissibleHistory") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.AdmissibleHistory`

Paper: [Definition 10.9 (Admissible phase history)](/chapter-10/#paper-10-9).
:::

:::definition "lean:AOCM.CotangentHamiltonianModel.liftHistory" (lean := "AOCM.CotangentHamiltonianModel.liftHistory") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.liftHistory`

Paper: [Definition 10.10 (Time–phase lift)](/chapter-10/#paper-10-10).
:::

:::definition "lean:AOCM.HamiltonianPrinciple" (lean := "AOCM.HamiltonianPrinciple") (autoDeps := true) (parent := "section-10")
`AOCM.HamiltonianPrinciple`

Paper: [Definition 10.11 (Hamiltonian principle: Hamilton's equations (symplectic form))](/chapter-10/#paper-10-11).
:::

:::definition "lean:AOCM.CotangentHamiltonianModel" (lean := "AOCM.CotangentHamiltonianModel") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel`

Paper: [Definition 10.12 (Cotangent Hamiltonian model)](/chapter-10/#paper-10-12).
:::

:::definition "lean:AOCM.CotangentHamiltonianModel.IsMotion" (lean := "AOCM.CotangentHamiltonianModel.IsMotion") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.IsMotion`

Paper: [Definition 10.12 (Cotangent Hamiltonian model)](/chapter-10/#paper-10-12), [Definition 10.13 (Hamiltonian motion)](/chapter-10/#paper-10-13).
:::

:::definition "lean:AOCM.CotangentHamiltonianModel.Motion" (lean := "AOCM.CotangentHamiltonianModel.Motion") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.Motion`

Paper: [Definition 10.13 (Hamiltonian motion)](/chapter-10/#paper-10-13).
:::

:::definition "lean:AOCM.Hamiltonian.SatisfiesSymplecticEquation" (lean := "AOCM.Hamiltonian.SatisfiesSymplecticEquation") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.SatisfiesSymplecticEquation`

Paper: [Definition 10.13 (Hamiltonian motion)](/chapter-10/#paper-10-13).
:::

:::definition "lean:AOCM.Canonical.field" (lean := "AOCM.Canonical.field") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Canonical.field_characterization" (lean := "AOCM.Canonical.field_characterization") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_characterization`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Canonical.field_unique" (lean := "AOCM.Canonical.field_unique") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_unique`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Canonical.field_smooth" (lean := "AOCM.Canonical.field_smooth") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_smooth`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::definition "lean:AOCM.Hamiltonian.field" (lean := "AOCM.Hamiltonian.field") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.field`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Canonical.sharp_smooth" (lean := "AOCM.Canonical.sharp_smooth") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.sharp_smooth`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Canonical.differential_smooth" (lean := "AOCM.Canonical.differential_smooth") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.differential_smooth`

Paper: [Definition 10.14 (Hamiltonian vector field)](/chapter-10/#paper-10-14).
:::

:::theorem "lean:AOCM.Hamiltonian.isMotion_iff_symplecticEquation" (lean := "AOCM.Hamiltonian.isMotion_iff_symplecticEquation") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.isMotion_iff_symplecticEquation`

Paper: [Proposition 10.15 (Hamiltonian motion: symplectic and vector-field equations)](/chapter-10/#paper-10-15).
:::

:::theorem "lean:AOCM.Hamiltonian.eq_field_iff_symplecticEquation" (lean := "AOCM.Hamiltonian.eq_field_iff_symplecticEquation") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.eq_field_iff_symplecticEquation`

Paper: [Proposition 10.15 (Hamiltonian motion: symplectic and vector-field equations)](/chapter-10/#paper-10-15).
:::

:::definition "lean:AOCM.Hamiltonian.evolutionField" (lean := "AOCM.Hamiltonian.evolutionField") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.evolutionField`

Paper: [Definition 10.16 (Extended Hamiltonian field)](/chapter-10/#paper-10-16).
:::

:::theorem "lean:AOCM.Hamiltonian.liftedField_smooth" (lean := "AOCM.Hamiltonian.liftedField_smooth") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.liftedField_smooth`

Paper: [Proposition 10.17 (Hamiltonian evolution field)](/chapter-10/#paper-10-17).
:::

:::theorem "lean:AOCM.Hamiltonian.evolutionField_time_component" (lean := "AOCM.Hamiltonian.evolutionField_time_component") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.evolutionField_time_component`

Paper: [Proposition 10.17 (Hamiltonian evolution field)](/chapter-10/#paper-10-17).
:::

:::theorem "lean:AOCM.Hamiltonian.evolutionField_phase_component" (lean := "AOCM.Hamiltonian.evolutionField_phase_component") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.evolutionField_phase_component`

Paper: [Proposition 10.17 (Hamiltonian evolution field)](/chapter-10/#paper-10-17).
:::

:::theorem "lean:AOCM.Hamiltonian.eq_evolutionField_of_phase_component" (lean := "AOCM.Hamiltonian.eq_evolutionField_of_phase_component") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.eq_evolutionField_of_phase_component`

Paper: [Proposition 10.17 (Hamiltonian evolution field)](/chapter-10/#paper-10-17).
:::

:::theorem "lean:AOCM.Hamiltonian.existsUnique_evolutionField" (lean := "AOCM.Hamiltonian.existsUnique_evolutionField") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.existsUnique_evolutionField`

Paper: [Proposition 10.17 (Hamiltonian evolution field)](/chapter-10/#paper-10-17).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel_motion_iff" (lean := "AOCM.CotangentHamiltonianModel.toEvolutionModel_motion_iff") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.toEvolutionModel_motion_iff`

Paper: [Theorem 10.18 (Hamiltonian realization)](/chapter-10/#paper-10-18).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.realizes" (lean := "AOCM.CotangentHamiltonianModel.realizes") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.realizes`

Paper: [Theorem 10.18 (Hamiltonian realization)](/chapter-10/#paper-10-18).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.realizesModel" (lean := "AOCM.CotangentHamiltonianModel.realizesModel") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.realizesModel`

Paper: [Theorem 10.18 (Hamiltonian realization)](/chapter-10/#paper-10-18).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.realization_unique" (lean := "AOCM.CotangentHamiltonianModel.realization_unique") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.realization_unique`

Paper: [Theorem 10.18 (Hamiltonian realization)](/chapter-10/#paper-10-18).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.existsUnique_realization" (lean := "AOCM.CotangentHamiltonianModel.existsUnique_realization") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.existsUnique_realization`

Paper: [Theorem 10.18 (Hamiltonian realization)](/chapter-10/#paper-10-18).
:::

:::definition "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel" (lean := "AOCM.CotangentHamiltonianModel.toEvolutionModel") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.toEvolutionModel`

Paper: [Definition 10.19 (Associated evolution model (cotangent Hamiltonian))](/chapter-10/#paper-10-19).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel_field" (lean := "AOCM.CotangentHamiltonianModel.toEvolutionModel_field") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.toEvolutionModel_field`

Paper: [Definition 10.19 (Associated evolution model (cotangent Hamiltonian))](/chapter-10/#paper-10-19).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.motionEquiv_bijective" (lean := "AOCM.CotangentHamiltonianModel.motionEquiv_bijective") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.motionEquiv_bijective`

Paper: [Proposition 10.20 (Hamiltonian–evolution motion correspondence)](/chapter-10/#paper-10-20).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.motionEquiv_curve" (lean := "AOCM.CotangentHamiltonianModel.motionEquiv_curve") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.motionEquiv_curve`

Paper: [Proposition 10.20 (Hamiltonian–evolution motion correspondence)](/chapter-10/#paper-10-20).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.motionEquiv_isMaximal_iff" (lean := "AOCM.CotangentHamiltonianModel.motionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.motionEquiv_isMaximal_iff`

Paper: [Proposition 10.21 (Maximality under Hamiltonian realization)](/chapter-10/#paper-10-21).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.motionEquiv_extends_iff" (lean := "AOCM.CotangentHamiltonianModel.motionEquiv_extends_iff") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.motionEquiv_extends_iff`

Paper: [Proposition 10.21 (Maximality under Hamiltonian realization)](/chapter-10/#paper-10-21).
:::

:::theorem "lean:AOCM.CotangentHamiltonianModel.motionEquiv_restrict" (lean := "AOCM.CotangentHamiltonianModel.motionEquiv_restrict") (autoDeps := true) (parent := "section-10")
`AOCM.CotangentHamiltonianModel.motionEquiv_restrict`

Paper: [Proposition 10.21 (Maximality under Hamiltonian realization)](/chapter-10/#paper-10-21).
:::

:::theorem "lean:AOCM.Hamiltonian.motion_iff_coordinates" (lean := "AOCM.Hamiltonian.motion_iff_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.motion_iff_coordinates`

Paper: [Proposition 10.22 (Hamilton's equations (canonical coordinates))](/chapter-10/#paper-10-22).
:::

:::theorem "lean:AOCM.Canonical.eq_sharp_iff_coordinates" (lean := "AOCM.Canonical.eq_sharp_iff_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.eq_sharp_iff_coordinates`

Paper: [Proposition 10.22 (Hamilton's equations (canonical coordinates))](/chapter-10/#paper-10-22).
:::

:::theorem "lean:AOCM.Hamiltonian.phaseDifferential_chart" (lean := "AOCM.Hamiltonian.phaseDifferential_chart") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.phaseDifferential_chart`

Paper: [Proposition 10.22 (Hamilton's equations (canonical coordinates))](/chapter-10/#paper-10-22).
:::

:::theorem "lean:AOCM.Hamiltonian.field_iff_coordinates" (lean := "AOCM.Hamiltonian.field_iff_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.field_iff_coordinates`

Paper: [Proposition 10.22 (Hamilton's equations (canonical coordinates))](/chapter-10/#paper-10-22).
:::

:::theorem "lean:AOCM.PositionHamiltonian.hamiltonian_apply" (lean := "AOCM.PositionHamiltonian.hamiltonian_apply") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.hamiltonian_apply`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.field_coordinates" (lean := "AOCM.PositionHamiltonian.field_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.field_coordinates`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.history_isMotion" (lean := "AOCM.PositionHamiltonian.history_isMotion") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.history_isMotion`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.motion_coordinates" (lean := "AOCM.PositionHamiltonian.motion_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.motion_coordinates`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.motion_momentum_coordinate" (lean := "AOCM.PositionHamiltonian.motion_momentum_coordinate") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.motion_momentum_coordinate`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.existsUnique_global_motion" (lean := "AOCM.PositionHamiltonian.existsUnique_global_motion") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.existsUnique_global_motion`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.complete" (lean := "AOCM.PositionHamiltonian.complete") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.complete`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.momentum_hessian_zero" (lean := "AOCM.PositionHamiltonian.momentum_hessian_zero") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.momentum_hessian_zero`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::theorem "lean:AOCM.PositionHamiltonian.velocityRule_not_injective" (lean := "AOCM.PositionHamiltonian.velocityRule_not_injective") (autoDeps := true) (parent := "section-10")
`AOCM.PositionHamiltonian.velocityRule_not_injective`

Paper: [Example (Hamiltonian evolution with singular momentum Hessian)](/chapter-10/#paper-10-ex1).
:::

:::definition "lean:AOCM.Lagrangian.legendre" (lean := "AOCM.Lagrangian.legendre") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.legendre`

Paper: [Definition 10.23 (Legendre map)](/chapter-10/#paper-10-23).
:::

:::theorem "lean:AOCM.Lagrangian.regular_iff_localLegendre" (lean := "AOCM.Lagrangian.regular_iff_localLegendre") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.regular_iff_localLegendre`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.Lagrangian.momentum_coordinate" (lean := "AOCM.Lagrangian.momentum_coordinate") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.momentum_coordinate`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.Lagrangian.velocityHessian_coordinate" (lean := "AOCM.Lagrangian.velocityHessian_coordinate") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.velocityHessian_coordinate`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.Lagrangian.legendreCoordinates_bijective_iff" (lean := "AOCM.Lagrangian.legendreCoordinates_bijective_iff") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.legendreCoordinates_bijective_iff`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.Lagrangian.legendre_in_coordinates" (lean := "AOCM.Lagrangian.legendre_in_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.legendre_in_coordinates`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.localDiffeomorph_of_bijective_fderiv" (lean := "AOCM.localDiffeomorph_of_bijective_fderiv") (autoDeps := true) (parent := "section-10")
`AOCM.localDiffeomorph_of_bijective_fderiv`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::theorem "lean:AOCM.localDiffeomorphAt_chart_iff" (lean := "AOCM.localDiffeomorphAt_chart_iff") (autoDeps := true) (parent := "section-10")
`AOCM.localDiffeomorphAt_chart_iff`

Paper: [Proposition 10.24 (Regularity: local Legendre invertibility)](/chapter-10/#paper-10-24).
:::

:::definition "lean:AOCM.Lagrangian.IsHyperregular" (lean := "AOCM.Lagrangian.IsHyperregular") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.IsHyperregular`

Paper: [Definition 10.25 (Hyperregular Lagrangian)](/chapter-10/#paper-10-25).
:::

:::theorem "lean:AOCM.VariationalExamples.regular_not_hyperregular" (lean := "AOCM.VariationalExamples.regular_not_hyperregular") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.regular_not_hyperregular`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_det" (lean := "AOCM.VariationalExamples.expCosLagrangian_det") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_det`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_regular" (lean := "AOCM.VariationalExamples.expCosLagrangian_regular") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_regular`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_momentum_ne_zero" (lean := "AOCM.VariationalExamples.expCosLagrangian_momentum_ne_zero") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_momentum_ne_zero`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_periodic" (lean := "AOCM.VariationalExamples.expCosLagrangian_periodic") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_periodic`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_not_injective" (lean := "AOCM.VariationalExamples.expCosLagrangian_not_injective") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_not_injective`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::theorem "lean:AOCM.VariationalExamples.expCosLagrangian_not_hyperregular" (lean := "AOCM.VariationalExamples.expCosLagrangian_not_hyperregular") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.expCosLagrangian_not_hyperregular`

Paper: [Example (Regularity without global Legendre invertibility)](/chapter-10/#paper-10-ex2).
:::

:::definition "lean:AOCM.Lagrangian.Branch.hamiltonian" (lean := "AOCM.Lagrangian.Branch.hamiltonian") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.hamiltonian`

Paper: [Definition 10.26 (Legendre Hamiltonian)](/chapter-10/#paper-10-26).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.stationary_iff_hamiltonian" (lean := "AOCM.Lagrangian.Branch.stationary_iff_hamiltonian") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.stationary_iff_hamiltonian`

Paper: [Theorem 10.27 (Lagrangian–Hamiltonian correspondence (regular branch))](/chapter-10/#paper-10-27).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.reconstruct_unique" (lean := "AOCM.Lagrangian.Branch.reconstruct_unique") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.reconstruct_unique`

Paper: [Theorem 10.27 (Lagrangian–Hamiltonian correspondence (regular branch))](/chapter-10/#paper-10-27).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.history_bijection" (lean := "AOCM.Lagrangian.Branch.history_bijection") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.history_bijection`

Paper: [Theorem 10.27 (Lagrangian–Hamiltonian correspondence (regular branch))](/chapter-10/#paper-10-27), [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.nativeMotionEquiv_phaseLift" (lean := "AOCM.Lagrangian.Branch.nativeMotionEquiv_phaseLift") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.nativeMotionEquiv_phaseLift`

Paper: [Theorem 10.27 (Lagrangian–Hamiltonian correspondence (regular branch))](/chapter-10/#paper-10-27).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.nativeMotionEquiv_state" (lean := "AOCM.Lagrangian.Branch.nativeMotionEquiv_state") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.nativeMotionEquiv_state`

Paper: [Theorem 10.27 (Lagrangian–Hamiltonian correspondence (regular branch))](/chapter-10/#paper-10-27).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.evolutionField_conjugacy" (lean := "AOCM.Lagrangian.Branch.evolutionField_conjugacy") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.evolutionField_conjugacy`

Paper: [Proposition 10.28 (Legendre correspondence: evolution fields)](/chapter-10/#paper-10-28).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_isMaximal_iff" (lean := "AOCM.Lagrangian.Branch.modelMotionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.modelMotionEquiv_isMaximal_iff`

Paper: [Proposition 10.29 (Legendre correspondence: preservation of maximality)](/chapter-10/#paper-10-29).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_extends_iff" (lean := "AOCM.Lagrangian.Branch.modelMotionEquiv_extends_iff") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.modelMotionEquiv_extends_iff`

Paper: [Proposition 10.29 (Legendre correspondence: preservation of maximality)](/chapter-10/#paper-10-29).
:::

:::theorem "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_restrict" (lean := "AOCM.Lagrangian.Branch.modelMotionEquiv_restrict") (autoDeps := true) (parent := "section-10")
`AOCM.Lagrangian.Branch.modelMotionEquiv_restrict`

Paper: [Proposition 10.29 (Legendre correspondence: preservation of maximality)](/chapter-10/#paper-10-29).
:::

:::theorem "lean:AOCM.MassMetric.naturalHamiltonianOn_apply" (lean := "AOCM.MassMetric.naturalHamiltonianOn_apply") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.naturalHamiltonianOn_apply`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.MassMetric.three_formulationsOn" (lean := "AOCM.MassMetric.three_formulationsOn") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.three_formulationsOn`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.MassMetric.natural_reconstructOn" (lean := "AOCM.MassMetric.natural_reconstructOn") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.natural_reconstructOn`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.MassMetric.naturalBranchOn_restrictedLagrangian" (lean := "AOCM.MassMetric.naturalBranchOn_restrictedLagrangian") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.naturalBranchOn_restrictedLagrangian`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.MassMetric.naturalBranchOn_hamiltonian" (lean := "AOCM.MassMetric.naturalBranchOn_hamiltonian") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.naturalBranchOn_hamiltonian`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30).
:::

:::theorem "lean:AOCM.MassMetric.naturalBranchOn_phaseLift" (lean := "AOCM.MassMetric.naturalBranchOn_phaseLift") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.naturalBranchOn_phaseLift`

Paper: [Theorem 10.30 (Newtonian–Lagrangian–Hamiltonian correspondence)](/chapter-10/#paper-10-30), [Proposition 12.55 (Motion correspondence (cart–pendulum))](/chapter-12/#paper-12-55).
:::

:::theorem "lean:AOCM.MassMetric.naturalHamiltonianOn_legendre_energy" (lean := "AOCM.MassMetric.naturalHamiltonianOn_legendre_energy") (autoDeps := true) (parent := "section-10")
`AOCM.MassMetric.naturalHamiltonianOn_legendre_energy`

Paper: [Proposition 10.31 (Energy identification for natural systems)](/chapter-10/#paper-10-31).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_apply" (lean := "AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_apply") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_apply`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_legendre_energy" (lean := "AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_legendre_energy") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_legendre_energy`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_motion" (lean := "AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_motion") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_motion`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.inverseState_legendre" (lean := "AOCM.VariationalExamples.CaldirolaKanai.inverseState_legendre") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.inverseState_legendre`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.legendre_inverseState" (lean := "AOCM.VariationalExamples.CaldirolaKanai.legendre_inverseState") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.legendre_inverseState`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::theorem "lean:AOCM.VariationalExamples.CaldirolaKanai.hyperregular" (lean := "AOCM.VariationalExamples.CaldirolaKanai.hyperregular") (autoDeps := true) (parent := "section-10")
`AOCM.VariationalExamples.CaldirolaKanai.hyperregular`

Paper: [Example (Caldirola–Kanai Hamiltonian)](/chapter-10/#paper-10-ex3).
:::

:::definition "lean:AOCM.Canonical.bracket" (lean := "AOCM.Canonical.bracket") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket`

Paper: [Definition 10.32 (Poisson bracket (canonical form))](/chapter-10/#paper-10-32).
:::

:::theorem "lean:AOCM.Canonical.bracket_regular" (lean := "AOCM.Canonical.bracket_regular") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_regular`

Paper: [Definition 10.32 (Poisson bracket (canonical form))](/chapter-10/#paper-10-32).
:::

:::theorem "lean:AOCM.Canonical.bracket_algebra" (lean := "AOCM.Canonical.bracket_algebra") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_algebra`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.bracket_jacobi" (lean := "AOCM.Canonical.bracket_jacobi") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_jacobi`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.bracket_coordinates" (lean := "AOCM.Canonical.bracket_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_coordinates`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.field_add" (lean := "AOCM.Canonical.field_add") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_add`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.field_smul" (lean := "AOCM.Canonical.field_smul") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_smul`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.bracketValue_antisymm" (lean := "AOCM.Canonical.bracketValue_antisymm") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracketValue_antisymm`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.observableInChart_fderiv" (lean := "AOCM.Canonical.observableInChart_fderiv") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.observableInChart_fderiv`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.bracket_inChart" (lean := "AOCM.Canonical.bracket_inChart") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_inChart`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.field_coordinates" (lean := "AOCM.Canonical.field_coordinates") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.field_coordinates`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.constantBracket_jacobi" (lean := "AOCM.constantBracket_jacobi") (autoDeps := true) (parent := "section-10")
`AOCM.constantBracket_jacobi`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.ConfigurationManifold.phasePoissonMap_skew" (lean := "AOCM.ConfigurationManifold.phasePoissonMap_skew") (autoDeps := true) (parent := "section-10")
`AOCM.ConfigurationManifold.phasePoissonMap_skew`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.observableInChart_contDiffAt" (lean := "AOCM.Canonical.observableInChart_contDiffAt") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.observableInChart_contDiffAt`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.bracket_constantInChart" (lean := "AOCM.Canonical.bracket_constantInChart") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.bracket_constantInChart`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Canonical.observableInChart_bracket_eventuallyEq" (lean := "AOCM.Canonical.observableInChart_bracket_eventuallyEq") (autoDeps := true) (parent := "section-10")
`AOCM.Canonical.observableInChart_bracket_eventuallyEq`

Paper: [Proposition 10.33 (Poisson algebra of observables)](/chapter-10/#paper-10-33).
:::

:::theorem "lean:AOCM.Hamiltonian.observable_evolution" (lean := "AOCM.Hamiltonian.observable_evolution") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.observable_evolution`

Paper: [Proposition 10.34 (Hamiltonian evolution of observables)](/chapter-10/#paper-10-34).
:::

:::theorem "lean:AOCM.Hamiltonian.phaseDifferential_apply" (lean := "AOCM.Hamiltonian.phaseDifferential_apply") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.phaseDifferential_apply`

Paper: [Proposition 10.34 (Hamiltonian evolution of observables)](/chapter-10/#paper-10-34).
:::

:::theorem "lean:AOCM.Hamiltonian.timeDerivative_eq_mfderiv" (lean := "AOCM.Hamiltonian.timeDerivative_eq_mfderiv") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.timeDerivative_eq_mfderiv`

Paper: [Proposition 10.34 (Hamiltonian evolution of observables)](/chapter-10/#paper-10-34).
:::

:::theorem "lean:AOCM.Hamiltonian.energy_balance" (lean := "AOCM.Hamiltonian.energy_balance") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.energy_balance`

Paper: [Proposition 10.35 (Hamiltonian-energy balance)](/chapter-10/#paper-10-35).
:::

:::theorem "lean:AOCM.Hamiltonian.energy_constant" (lean := "AOCM.Hamiltonian.energy_constant") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.energy_constant`

Paper: [Theorem 10.36 (Conservation of an autonomous Hamiltonian)](/chapter-10/#paper-10-36).
:::

:::definition "lean:AOCM.CanonicalTransformation" (lean := "AOCM.CanonicalTransformation") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation`

Paper: [Definition 10.37 (Canonical transformation (time-independent))](/chapter-10/#paper-10-37).
:::

:::theorem "lean:AOCM.CanonicalTransformation.covariance" (lean := "AOCM.CanonicalTransformation.covariance") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.covariance`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.transformed_covariance" (lean := "AOCM.CanonicalTransformation.transformed_covariance") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.transformed_covariance`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.extend_mfderiv" (lean := "AOCM.CanonicalTransformation.extend_mfderiv") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.extend_mfderiv`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.mapState_contMDiff" (lean := "AOCM.CanonicalTransformation.mapState_contMDiff") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.mapState_contMDiff`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.phaseDifferential_mapState" (lean := "AOCM.CanonicalTransformation.phaseDifferential_mapState") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.phaseDifferential_mapState`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.field_mapState" (lean := "AOCM.CanonicalTransformation.field_mapState") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.field_mapState`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.mapHistory_isMotion" (lean := "AOCM.CanonicalTransformation.mapHistory_isMotion") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.mapHistory_isMotion`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.CanonicalTransformation.transformed_regular" (lean := "AOCM.CanonicalTransformation.transformed_regular") (autoDeps := true) (parent := "section-10")
`AOCM.CanonicalTransformation.transformed_regular`

Paper: [Proposition 10.38 (Canonical covariance of Hamiltonian dynamics)](/chapter-10/#paper-10-38).
:::

:::theorem "lean:AOCM.MomentumShift.inverse_shift" (lean := "AOCM.MomentumShift.inverse_shift") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.inverse_shift`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.shift_inverse" (lean := "AOCM.MomentumShift.shift_inverse") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.shift_inverse`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.canonical" (lean := "AOCM.MomentumShift.canonical") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.canonical`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.shift_contMDiff" (lean := "AOCM.MomentumShift.shift_contMDiff") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.shift_contMDiff`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.inverse_eq_shift_neg" (lean := "AOCM.MomentumShift.inverse_eq_shift_neg") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.inverse_eq_shift_neg`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.liouville_shift" (lean := "AOCM.MomentumShift.liouville_shift") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.liouville_shift`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.shiftInChart_fderiv" (lean := "AOCM.MomentumShift.shiftInChart_fderiv") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.shiftInChart_fderiv`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.shift_derivative_inChart" (lean := "AOCM.MomentumShift.shift_derivative_inChart") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.shift_derivative_inChart`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::theorem "lean:AOCM.MomentumShift.form_shift" (lean := "AOCM.MomentumShift.form_shift") (autoDeps := true) (parent := "section-10")
`AOCM.MomentumShift.form_shift`

Paper: [Example (Canonical momentum shift)](/chapter-10/#paper-10-ex4).
:::

:::definition "lean:AOCM.Hamiltonian.LocalEvolution" (lean := "AOCM.Hamiltonian.LocalEvolution") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution`

Paper: [Definition 10.39 (Local Hamiltonian evolution)](/chapter-10/#paper-10-39).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.symplectic" (lean := "AOCM.Hamiltonian.LocalEvolution.symplectic") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.symplectic`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.alternating_pullback_rate_zero" (lean := "AOCM.alternating_pullback_rate_zero") (autoDeps := true) (parent := "section-10")
`AOCM.alternating_pullback_rate_zero`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.inParameters_time" (lean := "AOCM.Hamiltonian.LocalEvolution.inParameters_time") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.inParameters_time`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.hamiltonian_pairing" (lean := "AOCM.Hamiltonian.LocalEvolution.hamiltonian_pairing") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.hamiltonian_pairing`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.inChart_pairing_rate_zero" (lean := "AOCM.Hamiltonian.LocalEvolution.inChart_pairing_rate_zero") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.inChart_pairing_rate_zero`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.pullback_initial" (lean := "AOCM.Hamiltonian.LocalEvolution.pullback_initial") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.pullback_initial`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.pullback_regular_rate" (lean := "AOCM.Hamiltonian.LocalEvolution.pullback_regular_rate") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.pullback_regular_rate`

Paper: [Theorem 10.40 (Symplecticity of Hamiltonian evolution)](/chapter-10/#paper-10-40).
:::

:::theorem "lean:AOCM.Hamiltonian.LocalEvolution.liouville" (lean := "AOCM.Hamiltonian.LocalEvolution.liouville") (autoDeps := true) (parent := "section-10")
`AOCM.Hamiltonian.LocalEvolution.liouville`

Paper: [Theorem 10.41 (Liouville's theorem: preservation of phase volume)](/chapter-10/#paper-10-41).
:::

:::theorem "lean:AOCM.DampingObstruction.no_hamiltonian" (lean := "AOCM.DampingObstruction.no_hamiltonian") (autoDeps := true) (parent := "section-10")
`AOCM.DampingObstruction.no_hamiltonian`

Paper: [Proposition 10.42 (Linear damping: obstruction for mechanical phase coordinates)](/chapter-10/#paper-10-42).
:::

:::theorem "lean:AOCM.DampingObstruction.required_partials" (lean := "AOCM.DampingObstruction.required_partials") (autoDeps := true) (parent := "section-10")
`AOCM.DampingObstruction.required_partials`

Paper: [Proposition 10.42 (Linear damping: obstruction for mechanical phase coordinates)](/chapter-10/#paper-10-42).
:::

:::theorem "lean:AOCM.Cartesian.cotangentChart_apply" (lean := "AOCM.Cartesian.cotangentChart_apply") (autoDeps := true) (parent := "section-10")
`AOCM.Cartesian.cotangentChart_apply`

Paper: [Proposition 10.42 (Linear damping: obstruction for mechanical phase coordinates)](/chapter-10/#paper-10-42).
:::

:::theorem "lean:AOCM.Cartesian.cotangentChart_symm_apply" (lean := "AOCM.Cartesian.cotangentChart_symm_apply") (autoDeps := true) (parent := "section-10")
`AOCM.Cartesian.cotangentChart_symm_apply`

Paper: [Proposition 10.42 (Linear damping: obstruction for mechanical phase coordinates)](/chapter-10/#paper-10-42).
:::
