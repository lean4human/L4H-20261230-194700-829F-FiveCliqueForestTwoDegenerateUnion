import Target
import Mathlib.Data.Fintype.Powerset

def FiveSplit.path : SimpleGraph (Fin 5) where
  Adj v w := v.val + 1 = w.val ∨ w.val + 1 = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> omega⟩

instance FiveSplit.pathDec : DecidableRel FiveSplit.path.Adj :=
  fun v w => inferInstanceAs
    (Decidable (v.val + 1 = w.val ∨ w.val + 1 = v.val))

theorem FiveSplit.pathSparse : sparseOrder FiveSplit.path 1 := by
  unfold sparseOrder
  decide +kernel

theorem FiveSplit.complSparse : sparseOrder FiveSplit.pathᶜ 2 := by
  unfold sparseOrder
  decide +kernel

theorem wishpool_solution : wishpool_target_prop :=
  ⟨FiveSplit.path, FiveSplit.pathᶜ, inferInstance, inferInstance,
    FiveSplit.pathSparse, FiveSplit.complSparse, sup_compl_eq_top⟩
