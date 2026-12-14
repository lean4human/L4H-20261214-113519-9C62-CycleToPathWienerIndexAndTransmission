import Target

open SimpleGraph

private theorem certifiedDistances {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : V → V → ℕ)
    (zero : ∀ u v, d u v = 0 ↔ u = v)
    (step : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (descend : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d u w = d v w + 1) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have lower : ∀ {u v} (p : G.Walk u v) (w : V), d u w ≤ p.length + d v w := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v x edge tail ih =>
      intro w
      have h := step u v w edge
      have ht := ih w
      simp only [Walk.length_cons]
      omega
  have upper (u w : V) : ∃ p : G.Walk u w, p.length = d u w := by
    generalize he : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp he
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      have hne : u ≠ w := by
        rintro rfl
        have := (zero u u).mpr rfl
        omega
      obtain ⟨v, edge, h⟩ := descend u w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have conn : G.Connected := ⟨fun u w => by
    obtain ⟨p, _⟩ := upper u w
    exact ⟨p⟩⟩
  refine ⟨conn, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper u w
    rw [← hp]
    exact G.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    simpa [hp, (zero w w).mpr rfl] using lower p w

private def lineDistance {n : ℕ} (u v : Fin n) : ℕ :=
  max u.val v.val - min u.val v.val

theorem pathDistance_eq {n : ℕ} (hn : 0 < n) (u v : Fin n) :
    (pathGraph n).dist u v = lineDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (certifiedDistances (pathGraph n) lineDistance ?_ ?_ ?_).2 u v
  · intro a b
    simp only [lineDistance, Fin.ext_iff]
    omega
  · intro a b c h
    rw [pathGraph_adj] at h
    simp only [lineDistance]
    omega
  · intro a c h
    have hnEq : a.val ≠ c.val := fun hEq => h (Fin.ext hEq)
    by_cases hlt : a.val < c.val
    · let b : Fin n := ⟨a.val + 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
      change max a.val c.val - min a.val c.val =
        max (a.val+1) c.val - min (a.val+1) c.val + 1
      omega
    · let b : Fin n := ⟨a.val - 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inr ?_), ?_⟩
      · change a.val - 1 + 1 = a.val
        omega
      · change max a.val c.val - min a.val c.val =
          max (a.val-1) c.val - min (a.val-1) c.val + 1
        omega

private def circleDistance {n : ℕ} (u v : Fin n) : ℕ :=
  min (lineDistance u v) (n - lineDistance u v)

private theorem cycleAdj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro (h|h)
    · by_cases huv : v.val ≤ u.val
      · rw [show n - v.val + u.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show u.val - v.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · by_cases huv : u.val ≤ v.val
      · rw [show n - u.val + v.val = n + (v.val - u.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show v.val - u.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  · intro h
    rcases h with h|h|h|h
    · right
      rw [show n - u.val + v.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · right
      rw [show n - u.val + v.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)

theorem cycleDistance_eq {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = circleDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine (certifiedDistances (cycleGraph n) circleDistance ?_ ?_ ?_).2 u v
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [circleDistance, lineDistance, Fin.ext_iff]
    omega
  · intro a b c edge
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    rw [cycleAdj hn] at edge
    simp only [circleDistance, lineDistance]
    omega
  · intro a c hne
    have hval : a.val ≠ c.val := fun h => hne (Fin.ext h)
    have ha := a.isLt
    have hc := c.isLt
    by_cases hf : (c.val + n - a.val) % n ≤ (a.val + n - c.val) % n
    · by_cases hwrap : a.val + 1 = n
      · let b : Fin n := ⟨0, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hwrap⟩))), ?_⟩
        rw [show (c.val + n - a.val) % n = c.val + 1 by
          rw [show c.val + n - a.val = c.val + 1 by omega, Nat.mod_eq_of_lt (by omega)],
          show (a.val + n - c.val) % n = a.val - c.val by
          rw [show a.val + n - c.val = n + (a.val - c.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max 0 c.val - min 0 c.val) (n - (max 0 c.val - min 0 c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val+1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inl rfl), ?_⟩
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (a.val+1) c.val - min (a.val+1) c.val)
            (n - (max (a.val+1) c.val - min (a.val+1) c.val)) + 1
        by_cases hac : a.val < c.val
        · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
            Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
          omega
        · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
            Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
          omega
    · by_cases hwrap : a.val = 0
      · let b : Fin n := ⟨n-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hwrap, by change n-1+1=n; omega⟩))), ?_⟩
        rw [show c.val + n - a.val = n + c.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (n-1) c.val - min (n-1) c.val)
            (n - (max (n-1) c.val - min (n-1) c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inl ?_)), ?_⟩
        · change a.val-1+1 = a.val
          omega
        · change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
            min (max (a.val-1) c.val - min (a.val-1) c.val)
              (n - (max (a.val-1) c.val - min (a.val-1) c.val)) + 1
          by_cases hac : a.val < c.val
          · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
              Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
            omega
          · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
              Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
            omega

private def deletionLabel {n : ℕ} (gone : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if gone.val + 1 + i.val < n then gone.val + 1 + i.val
    else gone.val + 1 + i.val - n, by
    have hg := gone.isLt
    have hi := i.isLt
    split <;> omega⟩

private theorem deletionLabel_ne {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    deletionLabel gone i ≠ gone := by
  intro h
  have he := congrArg Fin.val h
  have hg := gone.isLt
  have hi := i.isLt
  simp only [deletionLabel] at he
  split at he <;> omega

private def deletionEmbedding {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    {v : Fin n // v ∉ ({gone} : Finset (Fin n))} :=
  ⟨deletionLabel gone i, by simpa using deletionLabel_ne gone i⟩

private theorem deletionEmbedding_bijective {n : ℕ} (gone : Fin n) :
    Function.Bijective (deletionEmbedding gone) := by
  have hg := gone.isLt
  constructor
  · intro i j h
    have he := congrArg (fun x => (Subtype.val x).val) h
    have hi := i.isLt
    have hj := j.isLt
    simp only [deletionEmbedding, deletionLabel] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  · intro v
    have hv := v.val.isLt
    have hne : v.val.val ≠ gone.val := fun h => v.property (by simpa using Fin.ext h)
    by_cases h : gone.val < v.val.val
    · refine ⟨⟨v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega
    · refine ⟨⟨n + v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega

noncomputable def pathDeletionIso {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) :
    pathGraph (n-1) ≃g deleteVertices (cycleGraph n) {gone} where
  toEquiv := Equiv.ofBijective (deletionEmbedding gone) (deletionEmbedding_bijective gone)
  map_rel_iff' := by
    intro i j
    change (cycleGraph n).Adj (deletionLabel gone i) (deletionLabel gone j) ↔
      (pathGraph (n-1)).Adj i j
    rw [cycleAdj (by omega), pathGraph_adj]
    have hi := i.isLt
    have hj := j.isLt
    have hg := gone.isLt
    simp only [deletionLabel]
    split <;> split <;> omega

theorem deletionDistance_to_cut {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) (i : Fin (n-1)) :
    (cycleGraph n).dist ((pathDeletionIso hn gone) i).val gone =
      min (i.val + 1) (n - (i.val + 1)) := by
  change (cycleGraph n).dist (deletionLabel gone i) gone = _
  rw [cycleDistance_eq (by omega)]
  have hi := i.isLt
  have hg := gone.isLt
  simp only [circleDistance, lineDistance, deletionLabel]
  split <;> omega

private theorem twiceLineSum (n j : ℕ) (hj : j < n) :
    2 * (∑ i ∈ Finset.range n, (max j i - min j i)) =
      j * (j + 1) + (n-j-1) * (n-j) := by
  let k := n-j-1
  have hn : j + 1 + k = n := by dsimp [k]; omega
  have hleft : (∑ i ∈ Finset.range (j+1), (max j i - min j i)) =
      ∑ i ∈ Finset.range (j+1), i := by
    rw [← Finset.sum_range_reflect (fun x : ℕ => x) (j+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have hright : (∑ i ∈ Finset.range k, (max j (j+1+i) - min j (j+1+i))) =
      ∑ i ∈ Finset.range (k+1), i := by
    calc
      _ = ∑ i ∈ Finset.range k, (i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        omega
      _ = _ := by
        rw [show k+1 = 1+k by omega, Finset.sum_range_add]
        simp [Nat.add_comm]
  have sum_eq : (∑ i ∈ Finset.range n, (max j i - min j i)) =
      (∑ i ∈ Finset.range (j+1), i) + (∑ i ∈ Finset.range (k+1), i) := by
    rw [← hn, Finset.sum_range_add, hleft, hright]
  have h1 := Finset.sum_range_id_mul_two (j+1)
  have h2 := Finset.sum_range_id_mul_two (k+1)
  simp only [Nat.add_sub_cancel] at h1 h2
  rw [sum_eq, Nat.mul_add, Nat.mul_comm 2 _, h1, Nat.mul_comm 2 _, h2]
  rw [Nat.mul_comm (j+1) j, Nat.mul_comm (k+1) k]
  rw [show k + 1 = n-j by dsimp [k]; omega]

theorem twicePathTransmission {n : ℕ} (j : Fin n) :
    2 * (∑ i, (pathGraph n).dist j i) =
       j.val * (j.val+1) + (n-j.val-1) * (n-j.val) := by
  have hj := j.isLt
  simp_rw [pathDistance_eq (show 0 < n by omega), lineDistance]
  rw [Fin.sum_univ_eq_sum_range (fun i => max j.val i - min j.val i)]
  exact twiceLineSum n j.val hj

private theorem sumLineLast (m : ℕ) :
    (∑ i : Fin m, (m - i.val)) = (m+1).choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => m - i)]
  have hs := twiceLineSum (m+1) m (by omega)
  have h : (∑ i ∈ Finset.range (m+1), (max m i - min m i)) =
      ∑ i ∈ Finset.range m, (m - i) := by
    rw [Finset.sum_range_succ]
    simp
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [h] at hs
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hs
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_comm]
  omega

private theorem lineWiener (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, lineDistance i j) = 2 * (m+1).choose 3 := by
  induction m with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := m) (fun j => lineDistance (Fin.castSucc _) j)]
    rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc (fun j => lineDistance (Fin.last m) j)]
    have hp : ∀ i j : Fin m, lineDistance i.castSucc j.castSucc = lineDistance i j := fun _ _ => rfl
    have hr : ∀ i : Fin m, lineDistance i.castSucc (Fin.last m) = m - i.val := by
      intro i
      change max i.val m - min i.val m = m - i.val
      have hi := i.isLt
      omega
    have hl : ∀ j : Fin m, lineDistance (Fin.last m) j.castSucc = m - j.val := by
      intro j
      change max m j.val - min m j.val = m - j.val
      have hj := j.isLt
      omega
    have hd : lineDistance (Fin.last m) (Fin.last m) = 0 := by simp [lineDistance]
    simp only [hp, hr, hl, hd, ih, sumLineLast, Nat.add_zero]
    have hc : (m+1+1).choose 3 = (m+1).choose 2 + (m+1).choose 3 :=
      Nat.choose_succ_succ' (m+1) 2
    rw [hc]
    omega

theorem pathWiener {n : ℕ} (hn : 0 < n) :
    doubledWiener (pathGraph n) = 2 * (n+1).choose 3 := by
  simp only [doubledWiener, pathDistance_eq hn]
  exact lineWiener n

private theorem sumCycleLabels (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (2*k-1), min (i+1) (2*k-(i+1))) = k^2 := by
  have hsplit : 2*k-1 = k+(k-1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range k, min (i+1) (2*k-(i+1))) =
      ∑ i ∈ Finset.range k, (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have hright : (∑ i ∈ Finset.range (k-1), min (k+i+1) (2*k-(k+i+1))) =
      ∑ i ∈ Finset.range (k-1), (i+1) := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => i+1) (k-1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [hleft, hright]
  have replaceSum (m : ℕ) : (∑ i ∈ Finset.range m, (i+1)) =
      ∑ i ∈ Finset.range (m+1), i := by
    rw [show m+1 = 1+m by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  rw [replaceSum k, replaceSum (k-1), show k-1+1 = k by omega]
  have h1 := Finset.sum_range_id_mul_two (k+1)
  have h2 := Finset.sum_range_id_mul_two k
  have hpoly : (k+1) * k + k * (k-1) = 2*k^2 := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [Nat.add_sub_cancel] at h1
  omega

private theorem isoDistance {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (conn : G.Connected) (u v : V) :
    G.dist u v = H.dist (e u) (e v) := by
  have mappedDistanceBound {a b : V} :
      H.dist (e a) (e b) ≤ G.dist a b := by
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist a b
    simpa [hp] using (H.dist_le (p.map e.toHom))
  have backward {a b : W} :
      G.dist (e.symm a) (e.symm b) ≤ H.dist a b := by
    obtain ⟨p, hp⟩ := (e.connected_iff.mp conn).exists_walk_length_eq_dist a b
    simpa [hp] using (G.dist_le (p.map e.symm.toHom))
  exact le_antisymm (by simpa using (backward (a := e u) (b := e v))) mappedDistanceBound

private theorem cycleRootSum (k : ℕ) (hk : 2 ≤ k) (root : Fin (2*k)) :
    nCycleRootTransmission (2*k) root = k^2 := by
  have hn : 4 ≤ 2*k := by omega
  let e := (pathDeletionIso hn root).toEquiv
  have hsum : (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist (e i).val root) =
      ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
        (cycleGraph (2*k)).dist w.val root :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hmissing :
      (∑ w : Fin (2*k), (cycleGraph (2*k)).dist w root) =
        ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
          (cycleGraph (2*k)).dist w.val root := by
    let equiv : Option {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))} ≃ Fin (2*k) :=
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)).trans
        (Equiv.optionSubtypeNe root)
    have hs := Fintype.sum_equiv equiv
      (fun w => (cycleGraph (2*k)).dist (equiv w) root)
      (fun w => (cycleGraph (2*k)).dist w root) (fun _ => rfl)
    rw [← hs, Fintype.sum_option]
    simp [equiv]
  unfold nCycleRootTransmission
  simp_rw [SimpleGraph.dist_comm (u := root)]
  rw [hmissing, ← hsum]
  change (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist ((pathDeletionIso hn root) i).val root) = _
  simp_rw [deletionDistance_to_cut hn]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (i+1) (2*k-(i+1)))]
  exact sumCycleLabels k (by omega)

private theorem pathAfterFormula {n : ℕ} (hn : 4 ≤ n) (root gone : Fin n) (distinct : root ≠ gone) :
    2 * (∑ v, (deleteVertices (cycleGraph n) {gone}).dist
      ⟨root, by simpa using distinct⟩ v) =
      let b := (cycleGraph n).dist root gone
      b*(b-1)+(n-b-1)*(n-b) := by
  let e := pathDeletionIso hn gone
  let r : {v : Fin n // v ∉ ({gone} : Finset (Fin n))} :=
    ⟨root, by simpa using distinct⟩
  let index := e.symm r
  have he : e index = r := e.apply_symm_apply r
  have conn : (pathGraph (n-1)).Connected := connected_pathGraph.mpr (by omega)
  have hsum : (∑ i, (pathGraph (n-1)).dist index i) =
      ∑ v, (deleteVertices (cycleGraph n) {gone}).dist r v := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    change _ = (deleteVertices (cycleGraph n) {gone}).dist r (e i)
    rw [← he]
    exact isoDistance e conn index i
  have hb := deletionDistance_to_cut hn gone index
  change (cycleGraph n).dist (e index).val gone = _ at hb
  rw [he] at hb
  change (cycleGraph n).dist root gone = _ at hb
  change 2 * (∑ v, (deleteVertices (cycleGraph n) {gone}).dist r v) =
    (cycleGraph n).dist root gone * ((cycleGraph n).dist root gone-1) +
      (n-(cycleGraph n).dist root gone-1)*(n-(cycleGraph n).dist root gone)
  rw [← hsum, twicePathTransmission, hb]
  have hi := index.isLt
  by_cases h : index.val + 1 ≤ n - (index.val+1)
  · rw [min_eq_left h]
    rw [Nat.add_sub_cancel, show n - (index.val+1) = n-1-index.val by omega, Nat.mul_comm index.val]
  · rw [min_eq_right (by omega)]
    have h1 : n - (n - (index.val+1)) = index.val+1 := by omega
    have h2 : n - (index.val+1) = n-1-index.val := by omega
    have h3 : index.val+1-1 = index.val := by omega
    rw [h1, h2, h3]
    ac_rfl

private theorem afterWiener {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) :
    doubledWiener (deleteVertices (cycleGraph n) {gone}) = 2 * n.choose 3 := by
  let e := pathDeletionIso hn gone
  have conn : (pathGraph (n-1)).Connected := connected_pathGraph.mpr (by omega)
  have hs : doubledWiener (pathGraph (n-1)) = doubledWiener (deleteVertices (cycleGraph n) {gone}) := by
    unfold doubledWiener
    exact Fintype.sum_equiv e.toEquiv _ _ fun v =>
      Fintype.sum_equiv e.toEquiv _ _ fun w => isoDistance e conn v w
  rw [← hs, pathWiener (by omega), show n-1+1=n by omega]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn hEven root gone distinct
  obtain ⟨k, rfl⟩ := hEven
  have hk : 2 ≤ k := by omega
  have hsize : k+k = 2*k := by omega
  have ht : ∀ v : Fin (k+k), nCycleRootTransmission (k+k) v = k^2 := by
    rw [hsize]
    exact cycleRootSum k hk
  have hW : doubledWiener (cycleGraph (k+k)) = (k+k)*k^2 := by
    change (∑ v : Fin (k+k), nCycleRootTransmission (k+k) v) = _
    simp [ht]
  refine ⟨?_, pathAfterFormula hn root gone distinct, ?_⟩
  · rw [ht, hsize]
    have h : (2*k)^2 = 4*k^2 := by ring
    rw [h]
    omega
  · rw [hW, afterWiener hn]
    push_cast
    have h : ((k : ℤ) + k)^3 = 8 * (k : ℤ)^3 := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by decide : (8 : ℤ) ≠ 0)]
    ring
