import OMAReductions.R_oeis_a141116_R1

-- Credit: @ashish1909

namespace OMA
-- Repeated squaring keeps every product in ZMod p when checking the certificates.
private def fastPow {M : Type*} [Monoid M] (a : M) : ℕ → ℕ → M
  | 0, _ => 1
  | k+1, e =>
    let t := fastPow a k (e / 2)
    if e % 2 = 0 then t*t else t*t*a

private theorem fastPow_spec {M : Type*} [Monoid M] (a : M) (k e : ℕ)
    (h : e < 2 ^ k) : fastPow a k e = a ^ e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, fastPow]
  | succ k ih =>
    have h' : e / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    simp only [fastPow, ih _ h', ← pow_add, ← pow_succ]
    split <;> congr 1 <;> omega

private def prodPowers (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hp : ∀ x ∈ fs, x.1.Prime) (hd : q ∣ prodPowers fs) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp [prodPowers, hq.not_dvd_one] at hd
  | cons x xs ih =>
    change q ∣ x.1 ^ x.2 * prodPowers xs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨y, hy, e⟩ := ih (fun y hy => hp y (by simp [hy])) h
      exact ⟨y, by simp [hy], e⟩

private def smallPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d : Fin (p.sqrt + 1), 2 ≤ d.val → ¬ d.val ∣ p

private instance (p : ℕ) : Decidable (smallPrime p) := by
  unfold smallPrime
  infer_instance

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hu => ?_⟩
  exact h.2 ⟨d, by omega⟩ hd

private def valid (p g : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  let fuel := (p-1).log2 + 1
  p-1 < 2^fuel ∧ p-1 = prodPowers fs ∧ fastPow (g : ZMod p) fuel (p-1) = 1 ∧
  ∀ x ∈ fs, smallPrime x.1 ∧ fastPow (g : ZMod p) fuel ((p-1)/x.1) ≠ 1

private instance (p g : ℕ) (fs : List (ℕ × ℕ)) : Decidable (valid p g fs) := by
  unfold valid
  infer_instance

private theorem certified {p g : ℕ} {fs : List (ℕ × ℕ)} (h : valid p g fs) : p.Prime := by
  obtain ⟨le, prod, one, full⟩ := h
  apply lucas_primality p (g : ZMod p)
  · rwa [← fastPow_spec _ _ _ le]
  · intro q hq hd
    rw [prod] at hd
    obtain ⟨x, hx, rfl⟩ := prime_mem hq (fun x hx => smallPrime_sound (full x hx).1) hd
    rw [← fastPow_spec _ _ _ (lt_of_le_of_lt (Nat.div_le_self ..) le)]
    exact (full x hx).2


-- Each row stores a Lucas generator and the prime powers forming p - 1.
private abbrev Row := ℕ × List (ℕ × ℕ)

private def verifies (n : ℕ) (r : Row) : Prop :=
  let p := prodPowers r.2 + 1
  valid p r.1 r.2 ∧ (Nat.digits 10 p).length = n ∧ List.IsChain (· ≠ ·) (Nat.digits 10 p)

private instance (n : ℕ) (r : Row) : Decidable (verifies n r) := by
  unfold verifies
  infer_instance

private theorem witness {n : ℕ} {r : Row} (h : verifies n r) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ List.IsChain (· ≠ ·) (Nat.digits 10 p) :=
  ⟨prodPowers r.2 + 1, certified h.1, h.2⟩

private def rows : List Row := [
  (1, []),
  (2, [(2, 2), (3, 1)]),
  (2, [(2, 2), (5, 2)]),
  (3, [(2, 2), (11, 1), (23, 1)]),
  (3, [(2, 4), (7, 2), (13, 1)]),
  (5, [(2, 9), (3, 1), (67, 1)]),
  (3, [(2, 11), (7, 1), (71, 1)]),
  (3, [(2, 14), (643, 1)]),
  (3, [(2, 19), (197, 1)]),
  (3, [(2, 20), (997, 1)]),
  (5, [(2, 26), (3, 2), (17, 1)]),
  (10, [(2, 27), (3, 1), (7, 1), (37, 1)]),
  (3, [(2, 31), (5, 1), (97, 1)]),
  (5, [(2, 38), (3, 2), (7, 1)]),
  (5, [(2, 37), (3, 2), (107, 1)]),
  (3, [(2, 41), (461, 1)]),
  (6, [(2, 45), (13, 1), (23, 1)]),
  (3, [(2, 47), (11, 1), (67, 1)]),
  (6, [(2, 51), (5, 2), (23, 1)]),
  (7, [(2, 57), (3, 1), (5, 2)]),
  (3, [(2, 58), (7, 2), (13, 1)]),
  (3, [(2, 62), (223, 1)]),
  (3, [(2, 64), (7, 1), (79, 1)]),
  (5, [(2, 67), (3, 3), (37, 1)]),
  (31, [(2, 72), (3, 1), (5, 1), (17, 1)]),
  (3, [(2, 74), (19, 1), (61, 1)]),
  (3, [(2, 78), (29, 1), (53, 1)]),
  (43, [(2, 81), (3, 1), (11, 1), (17, 1)]),
  (7, [(2, 84), (3, 1), (13, 1), (29, 1)]),
  (10, [(2, 92), (3, 1), (17, 1)]),
  (3, [(2, 91), (5, 1), (157, 1)]),
  (3, [(2, 93), (7, 1), (13, 1), (29, 1)]),
  (3, [(2, 98), (11, 1), (167, 1)]),
  (31, [(2, 100), (3, 3), (59, 1)]),
  (7, [(2, 103), (3, 1), (5, 1), (11, 2)]),
  (3, [(2, 107), (1871, 1)]),
  (3, [(2, 114), (127, 1)]),
  (3, [(2, 115), (5, 1), (127, 1)]),
  (3, [(2, 119), (17, 1), (43, 1)]),
  (5, [(2, 121), (3, 1), (937, 1)]),
  (3, [(2, 126), (5, 1), (41, 1)]),
  (11, [(2, 129), (3, 1), (173, 1)]),
  (7, [(2, 131), (3, 1), (727, 1)]),
  (5, [(2, 133), (3, 1), (7, 1), (13, 1), (17, 1)]),
  (7, [(2, 135), (3, 2), (2179, 1)]),
  (3, [(2, 142), (13, 1), (73, 1)]),
  (7, [(2, 143), (3, 1), (5, 1), (347, 1)]),
  (13, [(2, 145), (3, 1), (41, 1), (103, 1)]),
  (3, [(2, 150), (11, 1), (503, 1)]),
  (47, [(2, 151), (3, 1), (5, 1), (11, 2), (13, 1)]),
  (3, [(2, 155), (5, 1), (661, 1)]),
  (5, [(2, 158), (3, 1), (17, 1), (499, 1)]),
  (5, [(2, 163), (3, 1), (1019, 1)]),
  (6, [(2, 168), (5, 1), (281, 1)]),
  (5, [(2, 169), (3, 2), (1109, 1)]),
  (29, [(2, 171), (3, 2), (5, 1), (347, 1)]),
  (3, [(2, 176), (2521, 1)]),
  (3, [(2, 176), (11, 1), (2441, 1)]),
  (5, [(2, 183), (3, 7)]),
  (23, [(2, 185), (3, 1), (5393, 1)]),
  (3, [(2, 188), (13807, 1)]),
  (5, [(2, 192), (3, 1), (7, 1), (347, 1)]),
  (3, [(2, 198), (13, 1), (79, 1)]),
  (6, [(2, 196), (5, 1), (7, 1), (13, 1), (41, 1)]),
  (3, [(2, 199), (11, 1), (23, 1), (173, 1)]),
  (3, [(2, 202), (42397, 1)]),
  (31, [(2, 208), (3, 2), (5, 1), (7, 1), (19, 1)]),
  (6, [(2, 208), (5, 1), (18731, 1)]),
  (7, [(2, 214), (3, 1), (17, 1), (23, 2)]),
  (13, [(2, 212), (3, 1), (5, 1), (13313, 1)]),
  (7, [(2, 224), (3, 1), (17, 1), (53, 1)]),
  (3, [(2, 221), (13, 1), (43, 1), (269, 1)]),
  (3, [(2, 226), (17, 1), (5399, 1)]),
  (23, [(2, 232), (3, 1), (5, 1), (11, 1), (71, 1)]),
  (3, [(2, 232), (31, 2), (37, 1)]),
  (3, [(2, 234), (23, 1), (7589, 1)]),
  (11, [(2, 239), (3, 1), (5, 1), (7, 1), (919, 1)]),
  (5, [(2, 243), (3, 1), (13859, 1)]),
  (13, [(2, 245), (3, 1), (41, 1), (263, 1)]),
  (10, [(2, 246), (3, 1), (11, 1), (6421, 1)]),
  (13, [(2, 250), (3, 5), (7, 1), (11, 1), (19, 1)]),
  (7, [(2, 250), (3, 2), (23, 1), (31, 1), (199, 1)]),
  (11, [(2, 256), (3, 1), (31, 1), (3361, 1)]),
  (3, [(2, 256), (2375473, 1)]),
  (6, [(2, 260), (5, 1), (23, 1), (8821, 1)]),
  (3, [(2, 265), (5, 1), (140269, 1)]),
  (7, [(2, 268), (3, 1), (5, 2), (23, 1), (439, 1)]),
  (19, [(2, 272), (3, 1), (31, 2), (409, 1)]),
  (13, [(2, 275), (3, 1), (160687, 1)]),
  (19, [(2, 276), (3, 3), (7, 1), (23, 1), (439, 1)]),
  (19, [(2, 280), (3, 2), (5, 1), (29, 1), (2069, 1)]),
  (3, [(2, 283), (163, 1), (18047, 1)]),
  (3, [(2, 286), (1283017, 1)]),
  (5, [(2, 291), (3, 1), (140123, 1)]),
  (3, [(2, 294), (5, 1), (347, 1), (373, 1)]),
  (11, [(2, 301), (3, 1), (5, 1), (17, 1), (227, 1)]),
  (10, [(2, 299), (3, 1), (7, 1), (11, 1), (23, 1), (223, 1)]),
  (41, [(2, 303), (3, 1), (5, 1), (7, 1), (31, 1), (1831, 1)]),
  (3, [(2, 304), (5, 1), (1756541, 1)]),
  (5, [(2, 311), (3, 4), (41, 1), (227, 1)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem checked : ∀ i : Fin 100, verifies (i.val + 1) rows[i.val]! := by
  decide +kernel

end OMA

theorem OMA.solution : OMA.R_oeis_a141116_R1.H1 := by
  intro n hn hb
  have h := witness (checked ⟨n-1, by omega⟩)
  simpa only [show n-1+1 = n by omega] using h
