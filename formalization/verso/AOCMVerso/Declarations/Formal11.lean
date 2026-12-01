import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "11. Ideal Holonomic Mechanics and Correspondences" =>
%%%
tag := "formal-11"
number := false
%%%

:::group "section-11"
Ideal Holonomic Mechanics and Correspondences
:::

:::definition "lean:AOCM.HolonomicConstraint" (lean := "AOCM.HolonomicConstraint") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint`

Paper: [Definition 11.1 (Holonomic constraint (time-independent))](/chapter-11/#paper-11-1).
:::

:::definition "lean:AOCM.HolonomicConstraint.stateMap" (lean := "AOCM.HolonomicConstraint.stateMap") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.stateMap`

Paper: [Definition 11.3 (Induced time–state map)](/chapter-11/#paper-11-3).
:::

:::definition "lean:AOCM.HolonomicConstraint.VirtualDisplacement" (lean := "AOCM.HolonomicConstraint.VirtualDisplacement") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.VirtualDisplacement`

Paper: [Definition 11.4 (Virtual displacement (holonomic))](/chapter-11/#paper-11-4).
:::

:::definition "lean:AOCM.HolonomicConstraint.virtualWork" (lean := "AOCM.HolonomicConstraint.virtualWork") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.virtualWork`

Paper: [Definition 11.5 (Virtual work)](/chapter-11/#paper-11-5).
:::

:::definition "lean:AOCM.HolonomicConstraint.IsIdealReaction" (lean := "AOCM.HolonomicConstraint.IsIdealReaction") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.IsIdealReaction`

Paper: [Definition 11.6 (Ideal constraint reaction)](/chapter-11/#paper-11-6).
:::

:::definition "lean:AOCM.HolonomicConstraint.reactionSpace" (lean := "AOCM.HolonomicConstraint.reactionSpace") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.reactionSpace`

Paper: [Definition 11.6 (Ideal constraint reaction)](/chapter-11/#paper-11-6).
:::

:::definition "lean:AOCM.HolonomicNewtonianPrinciple" (lean := "AOCM.HolonomicNewtonianPrinciple") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianPrinciple`

Paper: [Definition 11.7 (Holonomic Newtonian principle: Newton's second law with an ideal reaction)](/chapter-11/#paper-11-7).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel" (lean := "AOCM.HolonomicNewtonianModel") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel`

Paper: [Definition 11.8 (Holonomic Newtonian model)](/chapter-11/#paper-11-8).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.IsMotion" (lean := "AOCM.HolonomicNewtonianModel.IsMotion") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.IsMotion`

Paper: [Definition 11.8 (Holonomic Newtonian model)](/chapter-11/#paper-11-8), [Definition 11.9 (Holonomic Newtonian motion)](/chapter-11/#paper-11-9).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.Motion" (lean := "AOCM.HolonomicNewtonianModel.Motion") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.Motion`

Paper: [Definition 11.9 (Holonomic Newtonian motion)](/chapter-11/#paper-11-9).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.IsIdealMotion" (lean := "AOCM.HolonomicNewtonianModel.IsIdealMotion") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.IsIdealMotion`

Paper: [Definition 11.9 (Holonomic Newtonian motion)](/chapter-11/#paper-11-9).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.inducedForce" (lean := "AOCM.HolonomicNewtonianModel.inducedForce") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.inducedForce`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.inducedForce_regular" (lean := "AOCM.HolonomicNewtonianModel.inducedForce_regular") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.inducedForce_regular`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::theorem "lean:AOCM.HolonomicConstraint.exists_inducedMetric" (lean := "AOCM.HolonomicConstraint.exists_inducedMetric") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.exists_inducedMetric`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::theorem "lean:AOCM.HolonomicConstraint.differential_injective" (lean := "AOCM.HolonomicConstraint.differential_injective") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.differential_injective`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::theorem "lean:AOCM.HolonomicConstraint.pullbackForm_regular" (lean := "AOCM.HolonomicConstraint.pullbackForm_regular") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.pullbackForm_regular`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::theorem "lean:AOCM.HolonomicConstraint.inducedMetric_apply" (lean := "AOCM.HolonomicConstraint.inducedMetric_apply") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.inducedMetric_apply`

Paper: [Definition 11.10 (Induced force law)](/chapter-11/#paper-11-10).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.toNewtonianModel" (lean := "AOCM.HolonomicNewtonianModel.toNewtonianModel") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.toNewtonianModel`

Paper: [Definition 11.11 (Induced Newtonian model)](/chapter-11/#paper-11-11).
:::

:::theorem "lean:AOCM.HolonomicConstraint.induced_acceleration" (lean := "AOCM.HolonomicConstraint.induced_acceleration") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.induced_acceleration`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.Coordinates.residual_tangentLift" (lean := "AOCM.Coordinates.residual_tangentLift") (autoDeps := true) (parent := "section-11")
`AOCM.Coordinates.residual_tangentLift`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.MassMetric.natural_residual_tangent" (lean := "AOCM.MassMetric.natural_residual_tangent") (autoDeps := true) (parent := "section-11")
`AOCM.MassMetric.natural_residual_tangent`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.MassMetric.kinetic_residual_tangent" (lean := "AOCM.MassMetric.kinetic_residual_tangent") (autoDeps := true) (parent := "section-11")
`AOCM.MassMetric.kinetic_residual_tangent`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.HolonomicConstraint.kineticLagrangian_pullback" (lean := "AOCM.HolonomicConstraint.kineticLagrangian_pullback") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.kineticLagrangian_pullback`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.HolonomicConstraint.induced_connector" (lean := "AOCM.HolonomicConstraint.induced_connector") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.induced_connector`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.HolonomicConstraint.mapHistory_velocity" (lean := "AOCM.HolonomicConstraint.mapHistory_velocity") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicConstraint.mapHistory_velocity`

Paper: [Proposition 11.12 (Induced Levi–Civita acceleration)](/chapter-11/#paper-11-12).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic" (lean := "AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic`

Paper: [Theorem 11.13 (D'Alembert–Lagrange principle (holonomic): ambient–intrinsic correspondence)](/chapter-11/#paper-11-13), [Proposition 12.57 (Motion correspondence (cart–pendulum))](/chapter-12/#paper-12-57), [Proposition 12.63 (Cart–pendulum energy conservation)](/chapter-12/#paper-12-63).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.reaction_unique" (lean := "AOCM.HolonomicNewtonianModel.reaction_unique") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.reaction_unique`

Paper: [Proposition 11.14 (Ideal reaction along a holonomic motion)](/chapter-11/#paper-11-14).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_motion_iff" (lean := "AOCM.HolonomicNewtonianModel.toEvolutionModel_motion_iff") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.toEvolutionModel_motion_iff`

Paper: [Theorem 11.15 (Holonomic Newtonian realization)](/chapter-11/#paper-11-15).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.realizes" (lean := "AOCM.HolonomicNewtonianModel.realizes") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.realizes`

Paper: [Theorem 11.15 (Holonomic Newtonian realization)](/chapter-11/#paper-11-15).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.realizesModel" (lean := "AOCM.HolonomicNewtonianModel.realizesModel") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.realizesModel`

Paper: [Theorem 11.15 (Holonomic Newtonian realization)](/chapter-11/#paper-11-15).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.realization_unique" (lean := "AOCM.HolonomicNewtonianModel.realization_unique") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.realization_unique`

Paper: [Theorem 11.15 (Holonomic Newtonian realization)](/chapter-11/#paper-11-15).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.existsUnique_realization" (lean := "AOCM.HolonomicNewtonianModel.existsUnique_realization") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.existsUnique_realization`

Paper: [Theorem 11.15 (Holonomic Newtonian realization)](/chapter-11/#paper-11-15).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel" (lean := "AOCM.HolonomicNewtonianModel.toEvolutionModel") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.toEvolutionModel`

Paper: [Definition 11.16 (Associated evolution model (holonomic Newtonian))](/chapter-11/#paper-11-16).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_isSecondOrder" (lean := "AOCM.HolonomicNewtonianModel.toEvolutionModel_isSecondOrder") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.toEvolutionModel_isSecondOrder`

Paper: [Definition 11.16 (Associated evolution model (holonomic Newtonian))](/chapter-11/#paper-11-16).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_field" (lean := "AOCM.HolonomicNewtonianModel.toEvolutionModel_field") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.toEvolutionModel_field`

Paper: [Definition 11.16 (Associated evolution model (holonomic Newtonian))](/chapter-11/#paper-11-16).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.motionEquiv_bijective" (lean := "AOCM.HolonomicNewtonianModel.motionEquiv_bijective") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.motionEquiv_bijective`

Paper: [Proposition 11.17 (Holonomic Newtonian–evolution motion correspondence)](/chapter-11/#paper-11-17).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.motionEquiv_curve" (lean := "AOCM.HolonomicNewtonianModel.motionEquiv_curve") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.motionEquiv_curve`

Paper: [Proposition 11.17 (Holonomic Newtonian–evolution motion correspondence)](/chapter-11/#paper-11-17).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.motionEquiv_isMaximal_iff" (lean := "AOCM.HolonomicNewtonianModel.motionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.motionEquiv_isMaximal_iff`

Paper: [Proposition 11.18 (Maximality under holonomic Newtonian realization)](/chapter-11/#paper-11-18).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.motionEquiv_extends_iff" (lean := "AOCM.HolonomicNewtonianModel.motionEquiv_extends_iff") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.motionEquiv_extends_iff`

Paper: [Proposition 11.18 (Maximality under holonomic Newtonian realization)](/chapter-11/#paper-11-18).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.motionEquiv_restrict" (lean := "AOCM.HolonomicNewtonianModel.motionEquiv_restrict") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.motionEquiv_restrict`

Paper: [Proposition 11.18 (Maximality under holonomic Newtonian realization)](/chapter-11/#paper-11-18).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.maximal_ideal_extending_all" (lean := "AOCM.HolonomicNewtonianModel.maximal_ideal_extending_all") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.maximal_ideal_extending_all`

Paper: [Theorem 11.19 (Local determinism (ideal holonomic constraints): unique maximal motion)](/chapter-11/#paper-11-19).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.unique_maximal_ideal_motion" (lean := "AOCM.HolonomicNewtonianModel.unique_maximal_ideal_motion") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.unique_maximal_ideal_motion`

Paper: [Theorem 11.19 (Local determinism (ideal holonomic constraints): unique maximal motion)](/chapter-11/#paper-11-19).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.natural_reduction" (lean := "AOCM.HolonomicNewtonianModel.natural_reduction") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.natural_reduction`

Paper: [Theorem 11.20 (Holonomic reduction (natural Lagrangian))](/chapter-11/#paper-11-20).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.pullPotential_differential" (lean := "AOCM.HolonomicNewtonianModel.pullPotential_differential") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.pullPotential_differential`

Paper: [Theorem 11.20 (Holonomic reduction (natural Lagrangian))](/chapter-11/#paper-11-20).
:::

:::theorem "lean:AOCM.regular_constraint_manifold" (lean := "AOCM.regular_constraint_manifold") (autoDeps := true) (parent := "section-11")
`AOCM.regular_constraint_manifold`

Paper: [Proposition 11.21 (Holonomic degrees of freedom: regular constraint count)](/chapter-11/#paper-11-21).
:::

:::theorem "lean:AOCM.exists_regular_level_embedding" (lean := "AOCM.exists_regular_level_embedding") (autoDeps := true) (parent := "section-11")
`AOCM.exists_regular_level_embedding`

Paper: [Proposition 11.21 (Holonomic degrees of freedom: regular constraint count)](/chapter-11/#paper-11-21).
:::

:::theorem "lean:AOCM.exists_levelNormalChart" (lean := "AOCM.exists_levelNormalChart") (autoDeps := true) (parent := "section-11")
`AOCM.exists_levelNormalChart`

Paper: [Proposition 11.21 (Holonomic degrees of freedom: regular constraint count)](/chapter-11/#paper-11-21).
:::

:::theorem "lean:AOCM.level_inclusion_embedding" (lean := "AOCM.level_inclusion_embedding") (autoDeps := true) (parent := "section-11")
`AOCM.level_inclusion_embedding`

Paper: [Proposition 11.21 (Holonomic degrees of freedom: regular constraint count)](/chapter-11/#paper-11-21).
:::

:::theorem "lean:AOCM.ConstraintEquations.tangent_eq_kernel" (lean := "AOCM.ConstraintEquations.tangent_eq_kernel") (autoDeps := true) (parent := "section-11")
`AOCM.ConstraintEquations.tangent_eq_kernel`

Paper: [Proposition 11.22 (Tangent spaces of a regular constraint)](/chapter-11/#paper-11-22), [Proposition 12.27 (Rod-forest tangent spaces)](/chapter-12/#paper-12-27).
:::

:::theorem "lean:AOCM.ConstraintEquations.dimension_and_tangent" (lean := "AOCM.ConstraintEquations.dimension_and_tangent") (autoDeps := true) (parent := "section-11")
`AOCM.ConstraintEquations.dimension_and_tangent`

Paper: [Proposition 11.23 (Dimension of constrained position–velocity data)](/chapter-11/#paper-11-23).
:::

:::theorem "lean:AOCM.ConstraintEquations.ideal_iff_multipliers" (lean := "AOCM.ConstraintEquations.ideal_iff_multipliers") (autoDeps := true) (parent := "section-11")
`AOCM.ConstraintEquations.ideal_iff_multipliers`

Paper: [Proposition 11.24 (Lagrange multipliers: representation of ideal reactions)](/chapter-11/#paper-11-24).
:::

:::definition "lean:AOCM.ConstraintEquations.gram" (lean := "AOCM.ConstraintEquations.gram") (autoDeps := true) (parent := "section-11")
`AOCM.ConstraintEquations.gram`

Paper: [Definition 11.25 (Constraint Gram matrix)](/chapter-11/#paper-11-25).
:::

:::theorem "lean:AOCM.ConstraintEquations.gram_positive" (lean := "AOCM.ConstraintEquations.gram_positive") (autoDeps := true) (parent := "section-11")
`AOCM.ConstraintEquations.gram_positive`

Paper: [Proposition 11.26 (Positive definiteness of the constraint Gram matrix)](/chapter-11/#paper-11-26), [Proposition 12.35 (Rod-forest constraint Gram matrix)](/chapter-12/#paper-12-35).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.multiplierRHS" (lean := "AOCM.HolonomicNewtonianModel.multiplierRHS") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.multiplierRHS`

Paper: [Definition 11.27 (Constraint acceleration residual)](/chapter-11/#paper-11-27).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.multipliers" (lean := "AOCM.HolonomicNewtonianModel.multipliers") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.multipliers`

Paper: [Definition 11.28 (Constraint multiplier field)](/chapter-11/#paper-11-28).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.reactionState" (lean := "AOCM.HolonomicNewtonianModel.reactionState") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.reactionState`

Paper: [Definition 11.29 (Reconstructed constraint reaction field)](/chapter-11/#paper-11-29).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.reactionState_regular" (lean := "AOCM.HolonomicNewtonianModel.reactionState_regular") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.reactionState_regular`

Paper: [Proposition 11.30 (Regularity of the constraint reaction field)](/chapter-11/#paper-11-30).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.multiplier_reconstruction" (lean := "AOCM.HolonomicNewtonianModel.multiplier_reconstruction") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.multiplier_reconstruction`

Paper: [Theorem 11.31 (Lagrange multipliers (holonomic): reaction reconstruction)](/chapter-11/#paper-11-31).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.constraint_acceleration" (lean := "AOCM.HolonomicNewtonianModel.constraint_acceleration") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.constraint_acceleration`

Paper: [Theorem 11.31 (Lagrange multipliers (holonomic): reaction reconstruction)](/chapter-11/#paper-11-31).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.reactionState_ideal" (lean := "AOCM.HolonomicNewtonianModel.reactionState_ideal") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.reactionState_ideal`

Paper: [Theorem 11.31 (Lagrange multipliers (holonomic): reaction reconstruction)](/chapter-11/#paper-11-31).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.reactionValue_eq_state_of_ideal" (lean := "AOCM.HolonomicNewtonianModel.reactionValue_eq_state_of_ideal") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.reactionValue_eq_state_of_ideal`

Paper: [Theorem 11.31 (Lagrange multipliers (holonomic): reaction reconstruction)](/chapter-11/#paper-11-31).
:::

:::theorem "lean:AOCM.HolonomicExamples.sphere_reaction" (lean := "AOCM.HolonomicExamples.sphere_reaction") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicExamples.sphere_reaction`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::theorem "lean:AOCM.Cartesian.scalarMassMetric_acceleration" (lean := "AOCM.Cartesian.scalarMassMetric_acceleration") (autoDeps := true) (parent := "section-11")
`AOCM.Cartesian.scalarMassMetric_acceleration`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::theorem "lean:AOCM.SphericalConstraint.exists_constraint" (lean := "AOCM.SphericalConstraint.exists_constraint") (autoDeps := true) (parent := "section-11")
`AOCM.SphericalConstraint.exists_constraint`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::theorem "lean:AOCM.SphericalConstraint.scalar_hessian" (lean := "AOCM.SphericalConstraint.scalar_hessian") (autoDeps := true) (parent := "section-11")
`AOCM.SphericalConstraint.scalar_hessian`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::theorem "lean:AOCM.SphericalConstraint.unforced_ideal_iff_ambient" (lean := "AOCM.SphericalConstraint.unforced_ideal_iff_ambient") (autoDeps := true) (parent := "section-11")
`AOCM.SphericalConstraint.unforced_ideal_iff_ambient`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::theorem "lean:AOCM.HolonomicExamples.unforced_ideal_iff_free" (lean := "AOCM.HolonomicExamples.unforced_ideal_iff_free") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicExamples.unforced_ideal_iff_free`

Paper: [Example (Particle on a sphere: nonzero ideal reaction)](/chapter-11/#paper-11-ex1).
:::

:::definition "lean:AOCM.HolonomicNewtonianModel.IsEquilibrium" (lean := "AOCM.HolonomicNewtonianModel.IsEquilibrium") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.IsEquilibrium`

Paper: [Definition 11.32 (Constrained equilibrium)](/chapter-11/#paper-11-32).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_virtualWork" (lean := "AOCM.HolonomicNewtonianModel.equilibrium_iff_virtualWork") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.equilibrium_iff_virtualWork`

Paper: [Theorem 11.33 (Principle of virtual work (equilibrium))](/chapter-11/#paper-11-33).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.constant_ideal_iff" (lean := "AOCM.HolonomicNewtonianModel.constant_ideal_iff") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.constant_ideal_iff`

Paper: [Theorem 11.33 (Principle of virtual work (equilibrium))](/chapter-11/#paper-11-33).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.constant_appliedAlong" (lean := "AOCM.HolonomicNewtonianModel.constant_appliedAlong") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.constant_appliedAlong`

Paper: [Theorem 11.33 (Principle of virtual work (equilibrium))](/chapter-11/#paper-11-33).
:::

:::theorem "lean:AOCM.ReferenceConnection.acceleration_eq_zero_of_constant" (lean := "AOCM.ReferenceConnection.acceleration_eq_zero_of_constant") (autoDeps := true) (parent := "section-11")
`AOCM.ReferenceConnection.acceleration_eq_zero_of_constant`

Paper: [Theorem 11.33 (Principle of virtual work (equilibrium))](/chapter-11/#paper-11-33).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_critical" (lean := "AOCM.HolonomicNewtonianModel.equilibrium_iff_critical") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.equilibrium_iff_critical`

Paper: [Proposition 11.34 (Constrained potential energy: equilibrium criterion)](/chapter-11/#paper-11-34).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.pullScalar_differential" (lean := "AOCM.HolonomicNewtonianModel.pullScalar_differential") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.pullScalar_differential`

Paper: [Proposition 11.34 (Constrained potential energy: equilibrium criterion)](/chapter-11/#paper-11-34).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_multipliers" (lean := "AOCM.HolonomicNewtonianModel.equilibrium_iff_multipliers") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.equilibrium_iff_multipliers`

Paper: [Proposition 11.35 (Constrained potential energy: equilibrium multipliers)](/chapter-11/#paper-11-35).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.second_variation" (lean := "AOCM.HolonomicNewtonianModel.second_variation") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.second_variation`

Paper: [Proposition 11.36 (Constrained potential energy: second variation)](/chapter-11/#paper-11-36).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.augmentedPotential_pullback" (lean := "AOCM.HolonomicNewtonianModel.augmentedPotential_pullback") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.augmentedPotential_pullback`

Paper: [Proposition 11.36 (Constrained potential energy: second variation)](/chapter-11/#paper-11-36).
:::

:::theorem "lean:AOCM.HolonomicNewtonianModel.augmentedPotential_critical" (lean := "AOCM.HolonomicNewtonianModel.augmentedPotential_critical") (autoDeps := true) (parent := "section-11")
`AOCM.HolonomicNewtonianModel.augmentedPotential_critical`

Paper: [Proposition 11.36 (Constrained potential energy: second variation)](/chapter-11/#paper-11-36).
:::

:::theorem "lean:AOCM.MassMetric.hessian_pullback_of_critical" (lean := "AOCM.MassMetric.hessian_pullback_of_critical") (autoDeps := true) (parent := "section-11")
`AOCM.MassMetric.hessian_pullback_of_critical`

Paper: [Proposition 11.36 (Constrained potential energy: second variation)](/chapter-11/#paper-11-36).
:::

:::theorem "lean:AOCM.MassMetric.hessian_minimum_test" (lean := "AOCM.MassMetric.hessian_minimum_test") (autoDeps := true) (parent := "section-11")
`AOCM.MassMetric.hessian_minimum_test`

Paper: [Proposition 11.37 (Potential energy: sufficient condition for a strict minimum)](/chapter-11/#paper-11-37), [Proposition 11.38 (Potential energy: necessary second-order condition for a minimum)](/chapter-11/#paper-11-38).
:::
