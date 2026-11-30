import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "4. Newtonian Mechanics" =>
%%%
tag := "formal-4"
number := false
%%%

:::group "section-4"
Newtonian Mechanics
:::

:::definition "lean:AOCM.MassMetric" (lean := "AOCM.MassMetric") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::theorem "lean:AOCM.MassMetric.flat_bijective" (lean := "AOCM.MassMetric.flat_bijective") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.flat_bijective`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::theorem "lean:AOCM.MassMetric.sharp_flat" (lean := "AOCM.MassMetric.sharp_flat") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.sharp_flat`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::theorem "lean:AOCM.MassMetric.flat_sharp" (lean := "AOCM.MassMetric.flat_sharp") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.flat_sharp`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::theorem "lean:AOCM.MassMetric.sharp_smooth" (lean := "AOCM.MassMetric.sharp_smooth") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.sharp_smooth`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::theorem "lean:AOCM.MassMetric.sharp_force_contMDiff" (lean := "AOCM.MassMetric.sharp_force_contMDiff") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.sharp_force_contMDiff`

Paper: [Definition 4.1 (Mass metric)](/chapter-4/#paper-4-1).
:::

:::definition "lean:AOCM.ReferenceConnection" (lean := "AOCM.ReferenceConnection") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.leibniz" (lean := "AOCM.ReferenceConnection.leibniz") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.leibniz`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.torsion_identity" (lean := "AOCM.ReferenceConnection.torsion_identity") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.torsion_identity`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.apply_smooth" (lean := "AOCM.ReferenceConnection.apply_smooth") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.apply_smooth`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.difference_symmetric" (lean := "AOCM.ReferenceConnection.difference_symmetric") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.difference_symmetric`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.cov_contMDiffOn" (lean := "AOCM.ReferenceConnection.cov_contMDiffOn") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.cov_contMDiffOn`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.cov_eq_of_frame_firstJet" (lean := "AOCM.ReferenceConnection.cov_eq_of_frame_firstJet") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.cov_eq_of_frame_firstJet`

Paper: [Definition 4.2 (Reference connection)](/chapter-4/#paper-4-2).
:::

:::definition "lean:AOCM.C1HistoryField" (lean := "AOCM.C1HistoryField") (autoDeps := true) (parent := "section-4")
`AOCM.C1HistoryField`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::definition "lean:AOCM.ReferenceConnection.along" (lean := "AOCM.ReferenceConnection.along") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.along`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::theorem "lean:AOCM.ReferenceConnection.along_eq_local" (lean := "AOCM.ReferenceConnection.along_eq_local") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.along_eq_local`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::theorem "lean:AOCM.ReferenceConnection.along_continuous" (lean := "AOCM.ReferenceConnection.along_continuous") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.along_continuous`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::definition "lean:AOCM.ConfigurationHistory.velocityField" (lean := "AOCM.ConfigurationHistory.velocityField") (autoDeps := true) (parent := "section-4")
`AOCM.ConfigurationHistory.velocityField`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::definition "lean:AOCM.ReferenceConnection.acceleration" (lean := "AOCM.ReferenceConnection.acceleration") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.acceleration`

Paper: [Definition 4.3 (Covariant acceleration of a history)](/chapter-4/#paper-4-3).
:::

:::theorem "lean:AOCM.ConfigurationChart.history_acceleration_components" (lean := "AOCM.ConfigurationChart.history_acceleration_components") (autoDeps := true) (parent := "section-4")
`AOCM.ConfigurationChart.history_acceleration_components`

Paper: [Proposition 4.4 (Coordinate acceleration relative to a connection)](/chapter-4/#paper-4-4).
:::

:::theorem "lean:AOCM.ConfigurationChart.history_velocity_expansion" (lean := "AOCM.ConfigurationChart.history_velocity_expansion") (autoDeps := true) (parent := "section-4")
`AOCM.ConfigurationChart.history_velocity_expansion`

Paper: [Proposition 4.4 (Coordinate acceleration relative to a connection)](/chapter-4/#paper-4-4).
:::

:::theorem "lean:AOCM.ConfigurationChart.history_acceleration_expansion" (lean := "AOCM.ConfigurationChart.history_acceleration_expansion") (autoDeps := true) (parent := "section-4")
`AOCM.ConfigurationChart.history_acceleration_expansion`

Paper: [Proposition 4.4 (Coordinate acceleration relative to a connection)](/chapter-4/#paper-4-4).
:::

:::theorem "lean:AOCM.ConfigurationChart.connectionCoefficient_smooth" (lean := "AOCM.ConfigurationChart.connectionCoefficient_smooth") (autoDeps := true) (parent := "section-4")
`AOCM.ConfigurationChart.connectionCoefficient_smooth`

Paper: [Proposition 4.4 (Coordinate acceleration relative to a connection)](/chapter-4/#paper-4-4).
:::

:::theorem "lean:AOCM.IntervalCoordinates.velocity_component_derivative" (lean := "AOCM.IntervalCoordinates.velocity_component_derivative") (autoDeps := true) (parent := "section-4")
`AOCM.IntervalCoordinates.velocity_component_derivative`

Paper: [Proposition 4.4 (Coordinate acceleration relative to a connection)](/chapter-4/#paper-4-4).
:::

:::theorem "lean:AOCM.ReferenceConnection.acceleration_continuous" (lean := "AOCM.ReferenceConnection.acceleration_continuous") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.acceleration_continuous`

Paper: [Proposition 4.5 (Continuity of covariant acceleration)](/chapter-4/#paper-4-5).
:::

:::definition "lean:AOCM.GeneralizedForceLaw" (lean := "AOCM.GeneralizedForceLaw") (autoDeps := true) (parent := "section-4")
`AOCM.GeneralizedForceLaw`

Paper: [Definition 4.6 (Generalized force law)](/chapter-4/#paper-4-6).
:::

:::definition "lean:AOCM.GeneralizedForceLaw.zero" (lean := "AOCM.GeneralizedForceLaw.zero") (autoDeps := true) (parent := "section-4")
`AOCM.GeneralizedForceLaw.zero`

Paper: [Definition 4.6 (Generalized force law)](/chapter-4/#paper-4-6).
:::

:::definition "lean:AOCM.MassMetric.forceOfVector" (lean := "AOCM.MassMetric.forceOfVector") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.forceOfVector`

Paper: [Definition 4.6 (Generalized force law)](/chapter-4/#paper-4-6).
:::

:::definition "lean:AOCM.ForceHistory" (lean := "AOCM.ForceHistory") (autoDeps := true) (parent := "section-4")
`AOCM.ForceHistory`

Paper: [Definition 4.7 (Force history)](/chapter-4/#paper-4-7).
:::

:::definition "lean:AOCM.GeneralizedForceLaw.alongHistory" (lean := "AOCM.GeneralizedForceLaw.alongHistory") (autoDeps := true) (parent := "section-4")
`AOCM.GeneralizedForceLaw.alongHistory`

Paper: [Definition 4.7 (Force history)](/chapter-4/#paper-4-7).
:::

:::theorem "lean:AOCM.GeneralizedForceLaw.alongHistory_contMDiff" (lean := "AOCM.GeneralizedForceLaw.alongHistory_contMDiff") (autoDeps := true) (parent := "section-4")
`AOCM.GeneralizedForceLaw.alongHistory_contMDiff`

Paper: [Definition 4.7 (Force history)](/chapter-4/#paper-4-7).
:::

:::definition "lean:AOCM.NewtonianPrinciple" (lean := "AOCM.NewtonianPrinciple") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianPrinciple`

Paper: [Definition 4.8 (Newtonian principle: Newton's second law (covariant form))](/chapter-4/#paper-4-8).
:::

:::definition "lean:AOCM.NewtonianModel" (lean := "AOCM.NewtonianModel") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel`

Paper: [Definition 4.9 (Newtonian model)](/chapter-4/#paper-4-9).
:::

:::definition "lean:AOCM.NewtonianModel.IsMotion" (lean := "AOCM.NewtonianModel.IsMotion") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.IsMotion`

Paper: [Definition 4.9 (Newtonian model)](/chapter-4/#paper-4-9), [Definition 4.10 (Newtonian motion)](/chapter-4/#paper-4-10).
:::

:::definition "lean:AOCM.NewtonianModel.Motion" (lean := "AOCM.NewtonianModel.Motion") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.Motion`

Paper: [Definition 4.10 (Newtonian motion)](/chapter-4/#paper-4-10).
:::

:::definition "lean:AOCM.ReferenceConnection.lawAcceleration" (lean := "AOCM.ReferenceConnection.lawAcceleration") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.lawAcceleration`

Paper: [Definition 4.11 (Covariant acceleration of a second-order field)](/chapter-4/#paper-4-11).
:::

:::definition "lean:AOCM.MaximalMotion.initialTime" (lean := "AOCM.MaximalMotion.initialTime") (autoDeps := true) (parent := "section-4")
`AOCM.MaximalMotion.initialTime`

Paper: [Definition 4.11 (Covariant acceleration of a second-order field)](/chapter-4/#paper-4-11).
:::

:::theorem "lean:AOCM.MaximalMotion.state_initialTime" (lean := "AOCM.MaximalMotion.state_initialTime") (autoDeps := true) (parent := "section-4")
`AOCM.MaximalMotion.state_initialTime`

Paper: [Definition 4.11 (Covariant acceleration of a second-order field)](/chapter-4/#paper-4-11).
:::

:::theorem "lean:AOCM.ReferenceConnection.lawAcceleration_eq_local" (lean := "AOCM.ReferenceConnection.lawAcceleration_eq_local") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.lawAcceleration_eq_local`

Paper: [Definition 4.11 (Covariant acceleration of a second-order field)](/chapter-4/#paper-4-11).
:::

:::definition "lean:AOCM.MassMetric.associatedForce" (lean := "AOCM.MassMetric.associatedForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce`

Paper: [Definition 4.12 (Force associated with a second-order field)](/chapter-4/#paper-4-12).
:::

:::theorem "lean:AOCM.MassMetric.associatedForce_apply" (lean := "AOCM.MassMetric.associatedForce_apply") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce_apply`

Paper: [Definition 4.12 (Force associated with a second-order field)](/chapter-4/#paper-4-12).
:::

:::theorem "lean:AOCM.MassMetric.associatedForce_on_motion" (lean := "AOCM.MassMetric.associatedForce_on_motion") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce_on_motion`

Paper: [Definition 4.12 (Force associated with a second-order field)](/chapter-4/#paper-4-12).
:::

:::theorem "lean:AOCM.MassMetric.associatedForce_bijective" (lean := "AOCM.MassMetric.associatedForce_bijective") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce_bijective`

Paper: [Theorem 4.13 (Force–dynamics correspondence)](/chapter-4/#paper-4-13).
:::

:::theorem "lean:AOCM.MassMetric.associatedForce_injective" (lean := "AOCM.MassMetric.associatedForce_injective") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce_injective`

Paper: [Theorem 4.13 (Force–dynamics correspondence)](/chapter-4/#paper-4-13).
:::

:::theorem "lean:AOCM.MassMetric.associatedForce_lawOfForce" (lean := "AOCM.MassMetric.associatedForce_lawOfForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.associatedForce_lawOfForce`

Paper: [Theorem 4.13 (Force–dynamics correspondence)](/chapter-4/#paper-4-13).
:::

:::theorem "lean:AOCM.MassMetric.lawOfForce_associatedForce" (lean := "AOCM.MassMetric.lawOfForce_associatedForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.lawOfForce_associatedForce`

Paper: [Theorem 4.13 (Force–dynamics correspondence)](/chapter-4/#paper-4-13).
:::

:::definition "lean:AOCM.MassMetric.lawOfForce" (lean := "AOCM.MassMetric.lawOfForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.lawOfForce`

Paper: [Definition 4.14 (Newtonian evolution field)](/chapter-4/#paper-4-14).
:::

:::theorem "lean:AOCM.MassMetric.lawOfForce_acceleration" (lean := "AOCM.MassMetric.lawOfForce_acceleration") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.lawOfForce_acceleration`

Paper: [Definition 4.14 (Newtonian evolution field)](/chapter-4/#paper-4-14).
:::

:::theorem "lean:AOCM.MassMetric.lawOfForce_coordinate_equation" (lean := "AOCM.MassMetric.lawOfForce_coordinate_equation") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.lawOfForce_coordinate_equation`

Paper: [Definition 4.14 (Newtonian evolution field)](/chapter-4/#paper-4-14).
:::

:::theorem "lean:AOCM.MassMetric.existsUnique_lawOfForce" (lean := "AOCM.MassMetric.existsUnique_lawOfForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.existsUnique_lawOfForce`

Paper: [Definition 4.14 (Newtonian evolution field)](/chapter-4/#paper-4-14).
:::

:::theorem "lean:AOCM.NewtonianModel.isMotion_iff_Newton" (lean := "AOCM.NewtonianModel.isMotion_iff_Newton") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.isMotion_iff_Newton`

Paper: [Proposition 4.15 (Newton's equation (covariant form))](/chapter-4/#paper-4-15).
:::

:::theorem "lean:AOCM.MassMetric.isMotion_iff_Newton" (lean := "AOCM.MassMetric.isMotion_iff_Newton") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.isMotion_iff_Newton`

Paper: [Proposition 4.15 (Newton's equation (covariant form))](/chapter-4/#paper-4-15).
:::

:::theorem "lean:AOCM.ReferenceConnection.connector_stateTangent" (lean := "AOCM.ReferenceConnection.connector_stateTangent") (autoDeps := true) (parent := "section-4")
`AOCM.ReferenceConnection.connector_stateTangent`

Paper: [Proposition 4.15 (Newton's equation (covariant form))](/chapter-4/#paper-4-15).
:::

:::theorem "lean:AOCM.NewtonianModel.toEvolutionModel_motion_iff" (lean := "AOCM.NewtonianModel.toEvolutionModel_motion_iff") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.toEvolutionModel_motion_iff`

Paper: [Theorem 4.16 (Newtonian realization)](/chapter-4/#paper-4-16).
:::

:::theorem "lean:AOCM.NewtonianModel.realizes" (lean := "AOCM.NewtonianModel.realizes") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.realizes`

Paper: [Theorem 4.16 (Newtonian realization)](/chapter-4/#paper-4-16).
:::

:::theorem "lean:AOCM.NewtonianModel.realizesModel" (lean := "AOCM.NewtonianModel.realizesModel") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.realizesModel`

Paper: [Theorem 4.16 (Newtonian realization)](/chapter-4/#paper-4-16).
:::

:::theorem "lean:AOCM.NewtonianModel.realization_unique" (lean := "AOCM.NewtonianModel.realization_unique") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.realization_unique`

Paper: [Theorem 4.16 (Newtonian realization)](/chapter-4/#paper-4-16).
:::

:::theorem "lean:AOCM.NewtonianModel.existsUnique_realization" (lean := "AOCM.NewtonianModel.existsUnique_realization") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.existsUnique_realization`

Paper: [Theorem 4.16 (Newtonian realization)](/chapter-4/#paper-4-16).
:::

:::definition "lean:AOCM.NewtonianModel.toEvolutionModel" (lean := "AOCM.NewtonianModel.toEvolutionModel") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.toEvolutionModel`

Paper: [Definition 4.17 (Associated evolution model (Newtonian))](/chapter-4/#paper-4-17).
:::

:::theorem "lean:AOCM.NewtonianModel.toEvolutionModel_isSecondOrder" (lean := "AOCM.NewtonianModel.toEvolutionModel_isSecondOrder") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.toEvolutionModel_isSecondOrder`

Paper: [Definition 4.17 (Associated evolution model (Newtonian))](/chapter-4/#paper-4-17).
:::

:::theorem "lean:AOCM.NewtonianModel.toEvolutionModel_field" (lean := "AOCM.NewtonianModel.toEvolutionModel_field") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.toEvolutionModel_field`

Paper: [Definition 4.17 (Associated evolution model (Newtonian))](/chapter-4/#paper-4-17).
:::

:::theorem "lean:AOCM.NewtonianModel.motionEquiv_bijective" (lean := "AOCM.NewtonianModel.motionEquiv_bijective") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.motionEquiv_bijective`

Paper: [Proposition 4.18 (Newtonian–evolution motion correspondence)](/chapter-4/#paper-4-18).
:::

:::theorem "lean:AOCM.NewtonianModel.motionEquiv_curve" (lean := "AOCM.NewtonianModel.motionEquiv_curve") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.motionEquiv_curve`

Paper: [Proposition 4.18 (Newtonian–evolution motion correspondence)](/chapter-4/#paper-4-18).
:::

:::theorem "lean:AOCM.NewtonianModel.motionEquiv_restrict" (lean := "AOCM.NewtonianModel.motionEquiv_restrict") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.motionEquiv_restrict`

Paper: [Proposition 4.19 (Maximality under Newtonian realization)](/chapter-4/#paper-4-19).
:::

:::theorem "lean:AOCM.NewtonianModel.motionEquiv_extends_iff" (lean := "AOCM.NewtonianModel.motionEquiv_extends_iff") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.motionEquiv_extends_iff`

Paper: [Proposition 4.19 (Maximality under Newtonian realization)](/chapter-4/#paper-4-19).
:::

:::theorem "lean:AOCM.NewtonianModel.motionEquiv_isMaximal_iff" (lean := "AOCM.NewtonianModel.motionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-4")
`AOCM.NewtonianModel.motionEquiv_isMaximal_iff`

Paper: [Proposition 4.19 (Maximality under Newtonian realization)](/chapter-4/#paper-4-19).
:::

:::definition "lean:AOCM.MassMetric.reconstructedForce" (lean := "AOCM.MassMetric.reconstructedForce") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.reconstructedForce`

Paper: [Definition 4.20 (Reconstructed force history)](/chapter-4/#paper-4-20).
:::

:::theorem "lean:AOCM.MassMetric.reconstructedForce_apply" (lean := "AOCM.MassMetric.reconstructedForce_apply") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.reconstructedForce_apply`

Paper: [Definition 4.20 (Reconstructed force history)](/chapter-4/#paper-4-20).
:::

:::theorem "lean:AOCM.MassMetric.reconstructedForce_eq_prescribed_iff" (lean := "AOCM.MassMetric.reconstructedForce_eq_prescribed_iff") (autoDeps := true) (parent := "section-4")
`AOCM.MassMetric.reconstructedForce_eq_prescribed_iff`

Paper: [Definition 4.20 (Reconstructed force history)](/chapter-4/#paper-4-20).
:::
