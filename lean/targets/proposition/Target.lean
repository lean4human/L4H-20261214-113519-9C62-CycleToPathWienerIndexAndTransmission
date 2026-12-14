import Mathlib

open SimpleGraph
open scoped Sym2

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ removed} :=
  G.induce {v | v ∉ removed}

noncomputable def nCycleRootTransmission (n : ℕ) (v : Fin n) : ℕ := ∑ w, (cycleGraph n).dist v w

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 4 ≤ n → Even n →
    ∀ (root gone : Fin n) (distinct : root ≠ gone),
      let b := (cycleGraph n).dist root gone
      let small := deleteVertices (cycleGraph n) {gone}
      let remains : {v : Fin n // v ∉ ({gone} : Finset (Fin n))} := ⟨root,by simpa using distinct⟩
      nCycleRootTransmission n root = n^2/4 ∧
      2*(∑ v, small.dist remains v) = b*(b-1)+(n-b-1)*(n-b) ∧
      (doubledWiener (cycleGraph n) : ℤ) - doubledWiener small =
        2*((n : ℤ)^3/8 - (n.choose 3 : ℤ))
