import Mathlib

abbrev SunletTarget.Vertex (n : ℕ) := Fin n × Fin 2

/-- Height zero lies on the cycle. Height one is its pendant neighbor. -/
def SunletTarget.graph (n : ℕ) : SimpleGraph (SunletTarget.Vertex n) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = 0 ∧ y.2 = 0 ∧ (SimpleGraph.cycleGraph n).Adj x.1 y.1)
  symm.symm := by
    rintro x y (⟨hi, hh⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨hi.symm, hh.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩
  loopless.irrefl := by simp

/-- The edge lengths of simple paths, including the length-zero path on the diagonal. -/
def SunletTarget.pathLengths {n : ℕ} (x y : SunletTarget.Vertex n) : Set ℕ :=
  {k | ∃ p : (SunletTarget.graph n).Walk x y, p.IsPath ∧ p.length = k}

noncomputable def SunletTarget.detourDistance {n : ℕ} (x y : SunletTarget.Vertex n) : ℕ :=
  sSup (SunletTarget.pathLengths x y)

/-- Definition 1.1, with nonempty proper vertex sets and detour distances. -/
def SunletTarget.IsDDD {n : ℕ} (S : Finset (SunletTarget.Vertex n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      SunletTarget.detourDistance w u ≠ SunletTarget.detourDistance w v

/-- Orders of DDD sets maximal under inclusion among all DDD sets. -/
def SunletTarget.maximalOrders (n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset (SunletTarget.Vertex n), Maximal SunletTarget.IsDDD S ∧ S.card = k}

/-- Both extrema are attained and equal to two for every sunlet. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    IsLeast (SunletTarget.maximalOrders n) 2 ∧ IsGreatest (SunletTarget.maximalOrders n) 2
