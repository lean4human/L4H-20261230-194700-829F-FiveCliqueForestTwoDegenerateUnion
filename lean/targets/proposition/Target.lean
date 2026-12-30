import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Sqrt

def sparseOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ k

def wishpool_target_prop : Prop :=
  ∃ (F D : SimpleGraph (Fin 5)) (df : DecidableRel F.Adj) (dd : DecidableRel D.Adj),
    @sparseOrder (Fin 5) F df 1 ∧ @sparseOrder (Fin 5) D dd 2 ∧ F ⊔ D = ⊤
