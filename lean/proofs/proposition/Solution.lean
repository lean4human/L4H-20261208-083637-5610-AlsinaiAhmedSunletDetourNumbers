-- trureturing-ref: 83f09341cbb0bcc9a12ebf34cc5329ef751faf20
import Target
import D5.S3.Combinatorics.Graph.Sunlet.DetourPath

open SimpleGraph.Walk

private theorem sunlet_orders_match (n : ℕ) :
    SunletTarget.maximalOrders n = AlsinaiAhmed.Sunlet.maximalDDDOrders n := rfl

private theorem sunlet_at_least_four (n : ℕ) (hn : 4 ≤ n) :
    IsLeast (SunletTarget.maximalOrders n) 2 ∧ IsGreatest (SunletTarget.maximalOrders n) 2 := by
  rw [sunlet_orders_match]
  obtain ⟨hmin, hmax⟩ := AlsinaiAhmed.Sunlet.sunlet_detour_numbers hn
  have hnonempty : (AlsinaiAhmed.Sunlet.maximalDDDOrders n).Nonempty := by
    by_contra! hempty
    rw [hempty, csSup_empty] at hmax
    exact (by decide : (0 : ℕ) ≠ 2) hmax
  have hbdd : BddAbove (AlsinaiAhmed.Sunlet.maximalDDDOrders n) := by
    refine ⟨Fintype.card (SunletTarget.Vertex n), ?_⟩
    rintro k ⟨S, _, rfl⟩
    exact Finset.card_le_univ S
  have htwo : 2 ∈ AlsinaiAhmed.Sunlet.maximalDDDOrders n :=
    hmax ▸ Nat.sSup_mem hnonempty hbdd
  exact ⟨⟨htwo, fun k hk => hmin ▸ csInf_le' hk⟩,
    ⟨htwo, fun k hk => hmax ▸ le_csSup hbdd hk⟩⟩

private theorem sunlet_leaf_neighbor {n : ℕ} {i : Fin n} {x : SunletTarget.Vertex n}
    (h : (SunletTarget.graph n).Adj (i, 1) x) : x = (i, 0) := by
  rcases h with ⟨hi, hh⟩ | ⟨hh, _, _⟩
  · exact Prod.ext hi.symm ((by decide : ∀ a : Fin 2, 1 ≠ a → a = 0) x.2 hh)
  · exact ((by decide : (1 : Fin 2) ≠ 0) hh).elim

private theorem sunlet_detour_symm {n : ℕ} (x y : SunletTarget.Vertex n) :
    SunletTarget.detourDistance x y = SunletTarget.detourDistance y x := by
  unfold SunletTarget.detourDistance
  congr 1
  ext k
  constructor <;> rintro ⟨p, hp, hk⟩ <;> exact ⟨p.reverse, hp.reverse, by simpa using hk⟩

private theorem sunlet_same_vertex {n : ℕ} (x : SunletTarget.Vertex n) :
    SunletTarget.detourDistance x x = 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨nil, IsPath.nil, rfl⟩
  · rintro k ⟨p, hp, rfl⟩
    rw [eq_nil_iff_nil.mpr (isPath_iff_nil.mp hp)]
    exact le_rfl

private theorem sunlet_leaf_core {n : ℕ} (i : Fin n) :
    SunletTarget.detourDistance (i, 1) (i, 0) = 1 := by
  have h : (SunletTarget.graph n).Adj (i, 1) (i, 0) :=
    Or.inl ⟨rfl, by change (1 : Fin 2) ≠ 0; decide⟩
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨cons h nil, by simp [cons_isPath_iff], rfl⟩
  · rintro k ⟨p, hp, rfl⟩
    cases p with
    | cons h' q =>
      have hx := sunlet_leaf_neighbor h'
      subst_vars
      rw [eq_nil_iff_nil.mpr (isPath_iff_nil.mp hp.of_cons)]
      exact le_rfl

private def triangleDistance (x y : SunletTarget.Vertex 3) : ℕ :=
  if x = y then 0 else if x.1 = y.1 then 1 else 2 + x.2.val + y.2.val

private theorem triangleDistance_eq (x y : SunletTarget.Vertex 3) :
    SunletTarget.detourDistance x y = triangleDistance x y := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) b with rfl | rfl
    · simpa [triangleDistance] using sunlet_same_vertex (i, (0 : Fin 2))
    · simpa [triangleDistance] using
        (sunlet_detour_symm (i, 0) (i, 1)).trans (sunlet_leaf_core i)
    · simpa [triangleDistance] using sunlet_leaf_core i
    · simpa [triangleDistance] using sunlet_same_vertex (i, (1 : Fin 2))
  · have hxy : (i, a) ≠ (j, b) := fun h => hij (congrArg Prod.fst h)
    have harc : max (i - j).val (j - i).val = 2 :=
      (by decide : ∀ k l : Fin 3, k ≠ l → max (k - l).val (l - k).val = 2) i j hij
    have h := (AlsinaiAhmed.Sunlet.sunlet_isGreatest_pathLength_of_index_ne
      (by decide : 3 ≤ 3) hij a b).csSup_eq
    change SunletTarget.detourDistance (i, a) (j, b) = _ at h
    simpa only [triangleDistance, hxy, hij, ite_false, harc] using h

private def triangleDDD (S : Finset (SunletTarget.Vertex 3)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → triangleDistance w u ≠ triangleDistance w v

local instance (S : Finset (SunletTarget.Vertex 3)) : Decidable (triangleDDD S) := by
  unfold triangleDDD
  infer_instance

private theorem triangleDDD_iff (S : Finset (SunletTarget.Vertex 3)) :
    SunletTarget.IsDDD S ↔ triangleDDD S := by
  simp only [SunletTarget.IsDDD, triangleDDD, triangleDistance_eq]

private theorem triangle_at_most_two :
    ∀ S : Finset (SunletTarget.Vertex 3), triangleDDD S → S.card ≤ 2 := by decide

private theorem triangle_pair (i : Fin 3) :
    triangleDDD ({(i, 0), (i, 1)} : Finset (SunletTarget.Vertex 3)) := by
  exact (by decide : ∀ j : Fin 3, triangleDDD {(j, 0), (j, 1)}) i

private theorem triangle_orders :
    IsLeast (SunletTarget.maximalOrders 3) 2 ∧ IsGreatest (SunletTarget.maximalOrders 3) 2 := by
  let pair (i : Fin 3) : Finset (SunletTarget.Vertex 3) := {(i, 0), (i, 1)}
  have pair_card (i : Fin 3) : (pair i).card = 2 := by simp [pair]
  have pair_max (i : Fin 3) : Maximal SunletTarget.IsDDD (pair i) := by
    refine ⟨(triangleDDD_iff _).mpr (triangle_pair i), ?_⟩
    intro T hT hsub
    have hcard := triangle_at_most_two T ((triangleDDD_iff T).mp hT)
    exact (Finset.eq_of_subset_of_card_le hsub (by rwa [pair_card])).ge
  have htwo : 2 ∈ SunletTarget.maximalOrders 3 := ⟨pair 0, pair_max 0, pair_card 0⟩
  have hone (x : SunletTarget.Vertex 3) : x ∈ pair x.1 := by
    rcases x with ⟨i, h⟩
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) h with rfl | rfl <;> simp [pair]
  refine ⟨⟨htwo, ?_⟩, ⟨htwo, ?_⟩⟩
  · rintro k ⟨S, hS, rfl⟩
    obtain ⟨x, hx⟩ := hS.1.1
    by_contra! hlt
    have hcard : S.card ≤ 1 := by omega
    have hsub : S ⊆ pair x.1 := by
      intro y hy
      rw [Finset.card_le_one.mp hcard y hy x hx]
      exact hone x
    have hle := Finset.card_le_card (hS.2 (pair_max x.1).1 hsub)
    rw [pair_card] at hle
    omega
  · rintro k ⟨S, hS, rfl⟩
    exact triangle_at_most_two S ((triangleDDD_iff S).mp hS.1)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | h
  · exact triangle_orders
  · exact sunlet_at_least_four n h
