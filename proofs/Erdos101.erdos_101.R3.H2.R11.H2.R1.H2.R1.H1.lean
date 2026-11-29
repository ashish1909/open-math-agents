import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1

/-!
To color one row, label its four disjoint blocks by the four colors. This
prescribes at most sixteen coordinates. If there are `N` coordinates in all,
at least `4^(N-s)` complete tables extend the prescription on a support of size
`s`. Count successful (row, table) pairs in both orders and take a table
maximizing the number of successful rows.
-/

open Finset
open scoped Classical

private theorem tables_bound {β : Type} (X U : Finset β) (hsub : U ⊆ X)
    (hsize : U.card ≤ 16) (target : β → Fin 4) :
    let extend (c : X → Fin 4) (x : β) := if h : x ∈ X then c ⟨x, h⟩ else 0
    4 ^ X.card ≤ 4^16 *
      (Finset.univ.filter (fun c : X → Fin 4 => ∀ x ∈ U, extend c x = target x)).card := by
  classical
  dsimp only
  let D := X \ U
  let put (f : D → Fin 4) (x : X) : Fin 4 :=
    if h : x.val ∈ D then f ⟨x.val, h⟩ else target x
  have hinj : Function.Injective put := by
    intro f g h
    funext y
    have hy : y.val ∈ X := (mem_sdiff.mp y.property).1
    have h' := congrFun h (⟨y.val, hy⟩ : X)
    simpa [put, y.property] using h'
  have hcount : 4 ^ D.card ≤
      (univ.filter (fun c : X → Fin 4 => ∀ x ∈ U,
        (if h : x ∈ X then c ⟨x,h⟩ else 0) = target x)).card := by
    have hi : (univ.image put) ⊆ univ.filter (fun c : X → Fin 4 => ∀ x ∈ U,
        (if h : x ∈ X then c ⟨x,h⟩ else 0) = target x) := by
      intro c hc
      obtain ⟨f, _, rfl⟩ := mem_image.mp hc
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      intro x hx
      have hd : x ∉ D := fun h => (mem_sdiff.mp h).2 hx
      simp [hsub hx, put, hd]
    simpa [card_image_of_injective _ hinj] using card_le_card hi
  have he : D.card + U.card = X.card := card_sdiff_add_card_eq_card hsub
  calc
    4 ^ X.card = 4 ^ U.card * 4 ^ D.card := by rw [← he, pow_add, mul_comm]
    _ ≤ 4^16 * _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsize) hcount

private theorem color_rows {ι α β : Type} (F : Finset ι) (E : ι → Finset α)
    (W : α → Finset β)
    (H : ∀ e ∈ F, (E e).card = 4 ∧ (E e : Set α).PairwiseDisjoint W ∧
      ∀ p ∈ E e, (W p).card ≤ 4) :
    ∃ (color : β → Fin 4) (G : Finset ι), G ⊆ F ∧ F.card ≤ 4^16 * G.card ∧
      ∀ e ∈ G, ∀ i : Fin 4, ∃ p ∈ E e, ∀ a ∈ W p, color a = i := by
  classical
  let U (e : ι) := (E e).biUnion W
  let X := F.biUnion U
  have hpat (e : ι) (he : e ∈ F) : ∃ f : β → Fin 4,
      ∀ i : Fin 4, ∃ p ∈ E e, ∀ x ∈ W p, f x = i := by
    obtain ⟨hcard, hdis, _⟩ := H e he
    let index : E e ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hcard)
    let block (x : β) (hx : x ∈ U e) := (mem_biUnion.mp hx).choose
    have hblock (x : β) (hx : x ∈ U e) : block x hx ∈ E e ∧ x ∈ W (block x hx) :=
      (mem_biUnion.mp hx).choose_spec
    refine ⟨fun x => if hx : x ∈ U e then index ⟨block x hx, (hblock x hx).1⟩ else 0, ?_⟩
    intro i
    let p := index.symm i
    refine ⟨p, p.property, ?_⟩
    intro x hx
    have hxu : x ∈ U e := mem_biUnion.mpr ⟨p, p.property, hx⟩
    simp only [dif_pos hxu]
    have hbp : block x hxu = p.val := by
      by_contra hne
      exact disjoint_left.mp (hdis (hblock x hxu).1 p.property hne) (hblock x hxu).2 hx
    simpa [hbp, p] using index.apply_symm_apply i
  let target (e : ι) : β → Fin 4 := if h : e ∈ F then (hpat e h).choose else fun _ => 0
  let extend (c : X → Fin 4) (x : β) := if h : x ∈ X then c ⟨x,h⟩ else 0
  let good (e : ι) (c : X → Fin 4) := ∀ x ∈ U e, extend c x = target e x
  let G (c : X → Fin 4) := F.filter (fun e => good e c)
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun c => (G c).card) ⟨fun _ => 0, mem_univ _⟩
  refine ⟨extend c, G c, filter_subset _ _, ?_, ?_⟩
  · have row (e : ι) (he : e ∈ F) : 4^X.card ≤
        4^16 * (univ.filter (good e)).card := by
      apply tables_bound X (U e) (fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩) _ (target e)
      calc
        (U e).card ≤ ∑ p ∈ E e, (W p).card := card_biUnion_le
        _ ≤ ∑ _p ∈ E e, 4 := sum_le_sum (H e he).2.2
        _ = 16 := by simp [(H e he).1]
    have swap : (∑ e ∈ F, (univ.filter (good e)).card) = ∑ d, (G d).card := by
      classical
      simp only [G, Finset.card_filter]
      exact sum_comm
    have bound : F.card * 4^X.card ≤ (4^16 * (G c).card) * 4^X.card := by
      calc
        F.card * 4^X.card = ∑ _e ∈ F, 4^X.card := by simp
        _ ≤ ∑ e ∈ F, 4^16 * (univ.filter (good e)).card := sum_le_sum row
        _ = 4^16 * ∑ d, (G d).card := by rw [← mul_sum, swap]
        _ ≤ 4^16 * ∑ _d : X → Fin 4, (G c).card :=
          Nat.mul_le_mul_left _ (sum_le_sum hc)
        _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right bound (by positivity)
  · intro e he i
    obtain ⟨hef, hag⟩ := mem_filter.mp he
    obtain ⟨p, hp, hh⟩ := (hpat e hef).choose_spec i
    refine ⟨p, hp, fun x hx => ?_⟩
    rw [hag x (mem_biUnion.mpr ⟨p,hp,hx⟩)]
    simpa [target, hef] using hh x hx

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1.H1 := @color_rows
