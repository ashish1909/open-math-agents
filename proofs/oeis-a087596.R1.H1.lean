import OMAReductions.R_oeis_a087596_R1

/-! # OEIS A087596, digit lengths 2 through 100

For the longer lengths the witnesses have the form `k * 10^m + 1`.
The decimal differences across the long string of zeros are all zero, so the
difference number has the form `b * 10^(m-1) + 1`. Both predecessors factor
as powers of 2 and 5 times small cofactors, making their Lucas certificates
short. For each witness we check the actual digit list and both certificates.
-/

-- Credit: @ashish1909
namespace OMA
namespace DigitDifferenceCertificates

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

-- The list gives the complete prime-power factorization of p - 1.
-- A generator passes Lucas's criterion when no listed prime can divide its index.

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

private def hasWitness (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (S_oeis_a087596.dd p).Prime

private theorem witness (n p q g h : ℕ) (fp fq : List (ℕ × ℕ))
    (digits : (Nat.digits 10 p).length = n ∧ S_oeis_a087596.dd p = q)
    (hp : valid p g fp) (hq : valid q h fq) : hasWitness n :=
  ⟨p, certified hp, digits.1, digits.2.symm ▸ certified hq⟩

set_option maxRecDepth 16384 in
private theorem length2 : hasWitness 2 :=
  witness 2 13 2 2 1
    [(2, 2), (3, 1)] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length3 : hasWitness 3 :=
  witness 3 101 11 2 2
    [(2, 2), (5, 2)] [(2, 1), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length4 : hasWitness 4 :=
  witness 4 1009 109 11 6
    [(2, 4), (3, 2), (7, 1)] [(2, 2), (3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length5 : hasWitness 5 :=
  witness 5 10009 1009 11 11
    [(2, 3), (3, 2), (139, 1)] [(2, 4), (3, 2), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length6 : hasWitness 6 :=
  witness 6 100363 10333 2 5
    [(2, 1), (3, 1), (43, 1), (389, 1)] [(2, 2), (3, 2), (7, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length7 : hasWitness 7 :=
  witness 7 1000381 100357 2 2
    [(2, 2), (3, 1), (16673, 1), (5, 1)] [(2, 2), (3, 1), (8363, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length8 : hasWitness 8 :=
  witness 8 (100036 * 10^2 + 1) (100336 * 10^1 + 1) 3 3
    [(2, 4), (89, 1), (281, 1), (5, 2)] [(2, 5), (6271, 1), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length9 : hasWitness 9 :=
  witness 9 (100176 * 10^3 + 1) (101616 * 10^2 + 1) 22 11
    [(2, 7), (3, 1), (2087, 1), (5, 3)] [(2, 6), (3, 1), (29, 1), (73, 1), (5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length10 : hasWitness 10 :=
  witness 10 (100279 * 10^4 + 1) (102529 * 10^3 + 1) 3 6
    [(100279, 1), (2, 4), (5, 4)] [(7, 1), (97, 1), (151, 1), (2, 3), (5, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length11 : hasWitness 11 :=
  witness 11 (100065 * 10^5 + 1) (100615 * 10^4 + 1) 38 3
    [(3, 1), (5, 6), (7, 1), (953, 1), (2, 5)] [(5, 5), (20123, 1), (2, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length12 : hasWitness 12 :=
  witness 12 (100090 * 10^6 + 1) (100990 * 10^5 + 1) 3 3
    [(2, 7), (5, 7), (10009, 1)] [(2, 6), (5, 6), (10099, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length13 : hasWitness 13 :=
  witness 13 (100099 * 10^7 + 1) (100909 * 10^6 + 1) 3 6
    [(31, 1), (3229, 1), (2, 7), (5, 7)] [(19, 1), (47, 1), (113, 1), (2, 6), (5, 6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length14 : hasWitness 14 :=
  witness 14 (100065 * 10^8 + 1) (100615 * 10^7 + 1) 11 6
    [(3, 1), (5, 9), (7, 1), (953, 1), (2, 8)] [(5, 8), (20123, 1), (2, 7)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length15 : hasWitness 15 :=
  witness 15 (100041 * 10^9 + 1) (100431 * 10^8 + 1) 13 11
    [(3, 1), (33347, 1), (2, 9), (5, 9)] [(3, 2), (11159, 1), (2, 8), (5, 8)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length16 : hasWitness 16 :=
  witness 16 (100030 * 10^10 + 1) (100330 * 10^9 + 1) 3 3
    [(2, 11), (5, 11), (7, 1), (1429, 1)] [(2, 10), (5, 10), (79, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length17 : hasWitness 17 :=
  witness 17 (100273 * 10^11 + 1) (102543 * 10^10 + 1) 3 11
    [(197, 1), (509, 1), (2, 11), (5, 11)] [(3, 1), (7, 1), (19, 1), (257, 1), (2, 10), (5, 10)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length18 : hasWitness 18 :=
  witness 18 (100548 * 10^12 + 1) (105148 * 10^11 + 1) 29 3
    [(2, 14), (3, 3), (7, 2), (19, 1), (5, 12)] [(2, 13), (97, 1), (271, 1), (5, 11)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length19 : hasWitness 19 :=
  witness 19 (100632 * 10^13 + 1) (106312 * 10^12 + 1) 31 19
    [(2, 16), (3, 1), (7, 1), (599, 1), (5, 13)] [(2, 15), (97, 1), (137, 1), (5, 12)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length20 : hasWitness 20 :=
  witness 20 (100137 * 10^14 + 1) (101247 * 10^13 + 1) 7 7
    [(3, 1), (29, 1), (1151, 1), (2, 14), (5, 14)] [(3, 1), (33749, 1), (2, 13), (5, 13)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length21 : hasWitness 21 :=
  witness 21 (100330 * 10^15 + 1) (103030 * 10^14 + 1) 3 3
    [(2, 16), (5, 16), (79, 1), (127, 1)] [(2, 15), (5, 15), (10303, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length22 : hasWitness 22 :=
  witness 22 (100246 * 10^16 + 1) (102226 * 10^15 + 1) 3 3
    [(2, 17), (50123, 1), (5, 16)] [(2, 16), (79, 1), (647, 1), (5, 15)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length23 : hasWitness 23 :=
  witness 23 (101062 * 10^17 + 1) (111642 * 10^16 + 1) 3 13
    [(2, 18), (13, 3), (23, 1), (5, 17)] [(2, 17), (3, 1), (23, 1), (809, 1), (5, 16)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length24 : hasWitness 24 :=
  witness 24 (100389 * 10^18 + 1) (103519 * 10^17 + 1) 17 3
    [(3, 1), (109, 1), (307, 1), (2, 18), (5, 18)] [(13, 1), (7963, 1), (2, 17), (5, 17)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length25 : hasWitness 25 :=
  witness 25 (100693 * 10^19 + 1) (106363 * 10^18 + 1) 3 3
    [(100693, 1), (2, 19), (5, 19)] [(106363, 1), (2, 18), (5, 18)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length26 : hasWitness 26 :=
  witness 26 (100323 * 10^20 + 1) (103113 * 10^19 + 1) 7 7
    [(3, 2), (71, 1), (157, 1), (2, 20), (5, 20)] [(3, 4), (19, 1), (67, 1), (2, 19), (5, 19)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length27 : hasWitness 27 :=
  witness 27 (100011 * 10^21 + 1) (100101 * 10^20 + 1) 7 11
    [(3, 1), (17, 1), (37, 1), (53, 1), (2, 21), (5, 21)] [(3, 1), (61, 1), (547, 1), (2, 20), (5, 20)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length28 : hasWitness 28 :=
  witness 28 (100137 * 10^22 + 1) (101247 * 10^21 + 1) 13 19
    [(3, 1), (29, 1), (1151, 1), (2, 22), (5, 22)] [(3, 1), (33749, 1), (2, 21), (5, 21)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length29 : hasWitness 29 :=
  witness 29 (101134 * 10^23 + 1) (110214 * 10^22 + 1) 3 33
    [(2, 24), (11, 1), (4597, 1), (5, 23)] [(2, 23), (3, 3), (13, 1), (157, 1), (5, 22)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length30 : hasWitness 30 :=
  witness 30 (100303 * 10^24 + 1) (103333 * 10^23 + 1) 3 6
    [(7, 2), (23, 1), (89, 1), (2, 24), (5, 24)] [(103333, 1), (2, 23), (5, 23)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length31 : hasWitness 31 :=
  witness 31 (101079 * 10^25 + 1) (111729 * 10^24 + 1) 14 21
    [(3, 2), (11, 1), (1021, 1), (2, 25), (5, 25)] [(3, 1), (37243, 1), (2, 24), (5, 24)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length32 : hasWitness 32 :=
  witness 32 (100930 * 10^26 + 1) (109630 * 10^25 + 1) 3 3
    [(2, 27), (5, 27), (10093, 1)] [(2, 26), (5, 26), (19, 1), (577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length33 : hasWitness 33 :=
  witness 33 (100176 * 10^27 + 1) (101616 * 10^26 + 1) 11 11
    [(2, 31), (3, 1), (2087, 1), (5, 27)] [(2, 30), (3, 1), (29, 1), (73, 1), (5, 26)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length34 : hasWitness 34 :=
  witness 34 (100747 * 10^28 + 1) (107337 * 10^27 + 1) 3 11
    [(100747, 1), (2, 28), (5, 28)] [(3, 1), (37, 1), (967, 1), (2, 27), (5, 27)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length35 : hasWitness 35 :=
  witness 35 (102199 * 10^29 + 1) (121809 * 10^28 + 1) 3 11
    [(102199, 1), (2, 29), (5, 29)] [(3, 1), (19, 1), (2137, 1), (2, 28), (5, 28)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length36 : hasWitness 36 :=
  witness 36 (102256 * 10^30 + 1) (120316 * 10^29 + 1) 3 3
    [(2, 34), (7, 1), (11, 1), (83, 1), (5, 30)] [(2, 31), (7, 1), (4297, 1), (5, 29)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length37 : hasWitness 37 :=
  witness 37 (101917 * 10^31 + 1) (118867 * 10^30 + 1) 3 3
    [(101917, 1), (2, 31), (5, 31)] [(7, 1), (16981, 1), (2, 30), (5, 30)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length38 : hasWitness 38 :=
  witness 38 (100699 * 10^32 + 1) (106309 * 10^31 + 1) 3 3
    [(100699, 1), (2, 32), (5, 32)] [(7, 1), (15187, 1), (2, 31), (5, 31)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length39 : hasWitness 39 :=
  witness 39 (100014 * 10^33 + 1) (100134 * 10^32 + 1) 14 7
    [(2, 34), (3, 1), (79, 1), (211, 1), (5, 33)] [(2, 33), (3, 2), (5563, 1), (5, 32)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length40 : hasWitness 40 :=
  witness 40 (100879 * 10^34 + 1) (108129 * 10^33 + 1) 3 13
    [(281, 1), (359, 1), (2, 34), (5, 34)] [(3, 1), (7, 1), (19, 1), (271, 1), (2, 33), (5, 33)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length41 : hasWitness 41 :=
  witness 41 (104082 * 10^35 + 1) (144862 * 10^34 + 1) 7 7
    [(2, 36), (3, 1), (11, 1), (19, 1), (83, 1), (5, 35)] [(2, 35), (72431, 1), (5, 34)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length42 : hasWitness 42 :=
  witness 42 (100075 * 10^36 + 1) (100725 * 10^35 + 1) 3 26
    [(5, 38), (4003, 1), (2, 36)] [(3, 1), (5, 37), (17, 1), (79, 1), (2, 35)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length43 : hasWitness 43 :=
  witness 43 (100741 * 10^37 + 1) (107331 * 10^36 + 1) 7 17
    [(100741, 1), (2, 37), (5, 37)] [(3, 1), (7, 1), (19, 1), (269, 1), (2, 36), (5, 36)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length44 : hasWitness 44 :=
  witness 44 (106447 * 10^38 + 1) (162037 * 10^37 + 1) 6 6
    [(11, 1), (9677, 1), (2, 38), (5, 38)] [(31, 1), (5227, 1), (2, 37), (5, 37)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length45 : hasWitness 45 :=
  witness 45 (102394 * 10^39 + 1) (121654 * 10^38 + 1) 3 3
    [(2, 40), (51197, 1), (5, 39)] [(2, 39), (13, 1), (4679, 1), (5, 38)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length46 : hasWitness 46 :=
  witness 46 (101259 * 10^40 + 1) (111349 * 10^39 + 1) 13 3
    [(3, 2), (11251, 1), (2, 40), (5, 40)] [(7, 1), (15907, 1), (2, 39), (5, 39)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length47 : hasWitness 47 :=
  witness 47 (101269 * 10^41 + 1) (111439 * 10^40 + 1) 6 3
    [(7, 1), (17, 1), (23, 1), (37, 1), (2, 41), (5, 41)] [(111439, 1), (2, 40), (5, 40)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length48 : hasWitness 48 :=
  witness 48 (101679 * 10^42 + 1) (115129 * 10^41 + 1) 7 3
    [(3, 1), (33893, 1), (2, 42), (5, 42)] [(7, 1), (16447, 1), (2, 41), (5, 41)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length49 : hasWitness 49 :=
  witness 49 (104535 * 10^43 + 1) (141225 * 10^42 + 1) 7 13
    [(3, 2), (5, 44), (23, 1), (101, 1), (2, 43)] [(3, 1), (5, 44), (7, 1), (269, 1), (2, 42)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length50 : hasWitness 50 :=
  witness 50 (102373 * 10^44 + 1) (121443 * 10^43 + 1) 3 17
    [(23, 1), (4451, 1), (2, 44), (5, 44)] [(3, 1), (7, 1), (5783, 1), (2, 43), (5, 43)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length51 : hasWitness 51 :=
  witness 51 (101236 * 10^45 + 1) (111136 * 10^44 + 1) 3 3
    [(2, 47), (25309, 1), (5, 45)] [(2, 49), (23, 1), (151, 1), (5, 44)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length52 : hasWitness 52 :=
  witness 52 (102679 * 10^46 + 1) (124129 * 10^45 + 1) 3 3
    [(102679, 1), (2, 46), (5, 46)] [(101, 1), (1229, 1), (2, 45), (5, 45)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length53 : hasWitness 53 :=
  witness 53 (100056 * 10^47 + 1) (100516 * 10^46 + 1) 7 3
    [(2, 50), (3, 1), (11, 1), (379, 1), (5, 47)] [(2, 48), (13, 1), (1933, 1), (5, 46)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length54 : hasWitness 54 :=
  witness 54 (103456 * 10^48 + 1) (131116 * 10^47 + 1) 3 3
    [(2, 53), (53, 1), (61, 1), (5, 48)] [(2, 49), (32779, 1), (5, 47)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length55 : hasWitness 55 :=
  witness 55 (104650 * 10^49 + 1) (142150 * 10^48 + 1) 6 3
    [(2, 50), (5, 51), (7, 1), (13, 1), (23, 1)] [(2, 49), (5, 50), (2843, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length56 : hasWitness 56 :=
  witness 56 (101361 * 10^50 + 1) (112351 * 10^49 + 1) 11 15
    [(3, 1), (13, 1), (23, 1), (113, 1), (2, 50), (5, 50)] [(283, 1), (397, 1), (2, 49), (5, 49)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length57 : hasWitness 57 :=
  witness 57 (102837 * 10^51 + 1) (126547 * 10^50 + 1) 13 3
    [(3, 1), (7, 1), (59, 1), (83, 1), (2, 51), (5, 51)] [(126547, 1), (2, 50), (5, 50)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length58 : hasWitness 58 :=
  witness 58 (102663 * 10^52 + 1) (124033 * 10^51 + 1) 7 6
    [(3, 2), (11, 1), (17, 1), (61, 1), (2, 52), (5, 52)] [(7, 1), (13, 1), (29, 1), (47, 1), (2, 51), (5, 51)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length59 : hasWitness 59 :=
  witness 59 (110376 * 10^53 + 1) (13416 * 10^52 + 1) 11 11
    [(2, 56), (3, 3), (7, 1), (73, 1), (5, 53)] [(2, 55), (3, 1), (13, 1), (43, 1), (5, 52)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length60 : hasWitness 60 :=
  witness 60 (101410 * 10^54 + 1) (113310 * 10^53 + 1) 11 7
    [(2, 55), (5, 55), (10141, 1)] [(2, 54), (3, 2), (5, 54), (1259, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length61 : hasWitness 61 :=
  witness 61 (100192 * 10^55 + 1) (101872 * 10^54 + 1) 3 3
    [(2, 60), (31, 1), (101, 1), (5, 55)] [(2, 58), (6367, 1), (5, 54)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length62 : hasWitness 62 :=
  witness 62 (100102 * 10^56 + 1) (101122 * 10^55 + 1) 3 3
    [(2, 57), (50051, 1), (5, 56)] [(2, 56), (7, 1), (31, 1), (233, 1), (5, 55)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length63 : hasWitness 63 :=
  witness 63 (100032 * 10^57 + 1) (100312 * 10^56 + 1) 7 7
    [(2, 63), (3, 1), (521, 1), (5, 57)] [(2, 59), (12539, 1), (5, 56)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length64 : hasWitness 64 :=
  witness 64 (105450 * 10^58 + 1) (151150 * 10^57 + 1) 31 3
    [(2, 59), (3, 1), (5, 60), (19, 1), (37, 1)] [(2, 58), (5, 59), (3023, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length65 : hasWitness 65 :=
  witness 65 (103153 * 10^59 + 1) (132423 * 10^58 + 1) 3 11
    [(29, 1), (3557, 1), (2, 59), (5, 59)] [(3, 1), (37, 1), (1193, 1), (2, 58), (5, 58)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length66 : hasWitness 66 :=
  witness 66 (114445 * 10^60 + 1) (30015 * 10^59 + 1) 3 13
    [(5, 61), (47, 1), (487, 1), (2, 60)] [(3, 2), (5, 60), (23, 1), (29, 1), (2, 59)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length67 : hasWitness 67 :=
  witness 67 (100023 * 10^61 + 1) (100213 * 10^60 + 1) 29 3
    [(3, 1), (7, 1), (11, 1), (433, 1), (2, 61), (5, 61)] [(100213, 1), (2, 60), (5, 60)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length68 : hasWitness 68 :=
  witness 68 (104973 * 10^62 + 1) (145243 * 10^61 + 1) 7 6
    [(3, 1), (11, 1), (3181, 1), (2, 62), (5, 62)] [(7, 1), (20749, 1), (2, 61), (5, 61)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length69 : hasWitness 69 :=
  witness 69 (110920 * 10^63 + 1) (19720 * 10^62 + 1) 3 3
    [(2, 66), (5, 64), (47, 1), (59, 1)] [(2, 65), (5, 63), (17, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length70 : hasWitness 70 :=
  witness 70 (100501 * 10^64 + 1) (105511 * 10^63 + 1) 6 3
    [(100501, 1), (2, 64), (5, 64)] [(7, 1), (15073, 1), (2, 63), (5, 63)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length71 : hasWitness 71 :=
  witness 71 (104989 * 10^65 + 1) (145119 * 10^64 + 1) 3 22
    [(67, 1), (1567, 1), (2, 65), (5, 65)] [(3, 1), (13, 1), (61, 2), (2, 64), (5, 64)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length72 : hasWitness 72 :=
  witness 72 (101260 * 10^66 + 1) (111460 * 10^65 + 1) 3 3
    [(2, 68), (5, 67), (61, 1), (83, 1)] [(2, 67), (5, 66), (5573, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length73 : hasWitness 73 :=
  witness 73 (112033 * 10^67 + 1) (12303 * 10^66 + 1) 3 7
    [(23, 1), (4871, 1), (2, 67), (5, 67)] [(3, 2), (1367, 1), (2, 66), (5, 66)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length74 : hasWitness 74 :=
  witness 74 (105772 * 10^68 + 1) (152052 * 10^67 + 1) 6 13
    [(2, 70), (31, 1), (853, 1), (5, 68)] [(2, 69), (3, 1), (12671, 1), (5, 67)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length75 : hasWitness 75 :=
  witness 75 (104311 * 10^69 + 1) (141201 * 10^68 + 1) 3 19
    [(104311, 1), (2, 69), (5, 69)] [(3, 2), (29, 1), (541, 1), (2, 68), (5, 68)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length76 : hasWitness 76 :=
  witness 76 (121984 * 10^70 + 1) (118144 * 10^69 + 1) 3 3
    [(2, 77), (953, 1), (5, 70)] [(2, 76), (13, 1), (71, 1), (5, 69)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length77 : hasWitness 77 :=
  witness 77 (101094 * 10^71 + 1) (111954 * 10^70 + 1) 17 11
    [(2, 72), (3, 1), (7, 1), (29, 1), (83, 1), (5, 71)] [(2, 71), (3, 1), (47, 1), (397, 1), (5, 70)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length78 : hasWitness 78 :=
  witness 78 (101356 * 10^72 + 1) (112216 * 10^71 + 1) 3 3
    [(2, 74), (25339, 1), (5, 72)] [(2, 74), (13, 2), (83, 1), (5, 71)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length79 : hasWitness 79 :=
  witness 79 (104362 * 10^73 + 1) (141342 * 10^72 + 1) 3 13
    [(2, 74), (52181, 1), (5, 73)] [(2, 73), (3, 1), (23557, 1), (5, 72)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length80 : hasWitness 80 :=
  witness 80 (100246 * 10^74 + 1) (102226 * 10^73 + 1) 6 6
    [(2, 75), (50123, 1), (5, 74)] [(2, 74), (79, 1), (647, 1), (5, 73)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length81 : hasWitness 81 :=
  witness 81 (105703 * 10^75 + 1) (152733 * 10^74 + 1) 6 11
    [(13, 1), (47, 1), (173, 1), (2, 75), (5, 75)] [(3, 1), (7, 2), (1039, 1), (2, 74), (5, 74)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length82 : hasWitness 82 :=
  witness 82 (101998 * 10^76 + 1) (118018 * 10^75 + 1) 3 6
    [(2, 77), (13, 1), (3923, 1), (5, 76)] [(2, 76), (59009, 1), (5, 75)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length83 : hasWitness 83 :=
  witness 83 (105762 * 10^77 + 1) (152142 * 10^76 + 1) 7 7
    [(2, 78), (3, 1), (17627, 1), (5, 77)] [(2, 77), (3, 1), (25357, 1), (5, 76)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length84 : hasWitness 84 :=
  witness 84 (100339 * 10^78 + 1) (103069 * 10^77 + 1) 3 3
    [(19, 1), (5281, 1), (2, 78), (5, 78)] [(103069, 1), (2, 77), (5, 77)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length85 : hasWitness 85 :=
  witness 85 (103807 * 10^79 + 1) (135877 * 10^78 + 1) 6 6
    [(11, 1), (9437, 1), (2, 79), (5, 79)] [(7, 2), (47, 1), (59, 1), (2, 78), (5, 78)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length86 : hasWitness 86 :=
  witness 86 (108180 * 10^80 + 1) (187780 * 10^79 + 1) 7 6
    [(2, 82), (3, 2), (5, 81), (601, 1)] [(2, 81), (5, 80), (41, 1), (229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length87 : hasWitness 87 :=
  witness 87 (105462 * 10^81 + 1) (151242 * 10^80 + 1) 19 17
    [(2, 82), (3, 5), (7, 1), (31, 1), (5, 81)] [(2, 81), (3, 1), (7, 1), (13, 1), (277, 1), (5, 80)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length88 : hasWitness 88 :=
  witness 88 (100030 * 10^82 + 1) (100330 * 10^81 + 1) 3 6
    [(2, 83), (5, 83), (7, 1), (1429, 1)] [(2, 82), (5, 82), (79, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length89 : hasWitness 89 :=
  witness 89 (103545 * 10^83 + 1) (132115 * 10^82 + 1) 7 3
    [(3, 3), (5, 84), (13, 1), (59, 1), (2, 83)] [(5, 83), (26423, 1), (2, 82)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length90 : hasWitness 90 :=
  witness 90 (102733 * 10^84 + 1) (125403 * 10^83 + 1) 6 7
    [(19, 1), (5407, 1), (2, 84), (5, 84)] [(3, 1), (41801, 1), (2, 83), (5, 83)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length91 : hasWitness 91 :=
  witness 91 (102243 * 10^85 + 1) (120213 * 10^84 + 1) 13 7
    [(3, 1), (173, 1), (197, 1), (2, 85), (5, 85)] [(3, 2), (19, 2), (37, 1), (2, 84), (5, 84)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length92 : hasWitness 92 :=
  witness 92 (104749 * 10^86 + 1) (143359 * 10^85 + 1) 3 3
    [(31, 2), (109, 1), (2, 86), (5, 86)] [(23, 2), (271, 1), (2, 85), (5, 85)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length93 : hasWitness 93 :=
  witness 93 (106741 * 10^87 + 1) (161331 * 10^86 + 1) 6 11
    [(173, 1), (617, 1), (2, 87), (5, 87)] [(3, 1), (53777, 1), (2, 86), (5, 86)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length94 : hasWitness 94 :=
  witness 94 (102306 * 10^88 + 1) (121366 * 10^87 + 1) 7 6
    [(2, 89), (3, 1), (17, 2), (59, 1), (5, 88)] [(2, 88), (7, 1), (8669, 1), (5, 87)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length95 : hasWitness 95 :=
  witness 95 (105976 * 10^89 + 1) (154216 * 10^88 + 1) 3 11
    [(2, 92), (13, 1), (1019, 1), (5, 89)] [(2, 91), (37, 1), (521, 1), (5, 88)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length96 : hasWitness 96 :=
  witness 96 (121291 * 10^90 + 1) (111781 * 10^89 + 1) 3 6
    [(121291, 1), (2, 90), (5, 90)] [(111781, 1), (2, 89), (5, 89)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length97 : hasWitness 97 :=
  witness 97 (101298 * 10^91 + 1) (111718 * 10^90 + 1) 13 3
    [(2, 92), (3, 1), (16883, 1), (5, 91)] [(2, 91), (83, 1), (673, 1), (5, 90)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length98 : hasWitness 98 :=
  witness 98 (101028 * 10^92 + 1) (111268 * 10^91 + 1) 13 3
    [(2, 94), (3, 1), (8419, 1), (5, 92)] [(2, 93), (27817, 1), (5, 91)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length99 : hasWitness 99 :=
  witness 99 (101191 * 10^93 + 1) (110881 * 10^92 + 1) 6 3
    [(47, 1), (2153, 1), (2, 93), (5, 93)] [(110881, 1), (2, 92), (5, 92)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem length100 : hasWitness 100 :=
  witness 100 (112237 * 10^94 + 1) (10147 * 10^93 + 1) 3 3
    [(112237, 1), (2, 94), (5, 94)] [(73, 1), (139, 1), (2, 93), (5, 93)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end DigitDifferenceCertificates

end OMA

theorem OMA.solution : OMA.R_oeis_a087596_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact OMA.DigitDifferenceCertificates.length2
  · exact OMA.DigitDifferenceCertificates.length3
  · exact OMA.DigitDifferenceCertificates.length4
  · exact OMA.DigitDifferenceCertificates.length5
  · exact OMA.DigitDifferenceCertificates.length6
  · exact OMA.DigitDifferenceCertificates.length7
  · exact OMA.DigitDifferenceCertificates.length8
  · exact OMA.DigitDifferenceCertificates.length9
  · exact OMA.DigitDifferenceCertificates.length10
  · exact OMA.DigitDifferenceCertificates.length11
  · exact OMA.DigitDifferenceCertificates.length12
  · exact OMA.DigitDifferenceCertificates.length13
  · exact OMA.DigitDifferenceCertificates.length14
  · exact OMA.DigitDifferenceCertificates.length15
  · exact OMA.DigitDifferenceCertificates.length16
  · exact OMA.DigitDifferenceCertificates.length17
  · exact OMA.DigitDifferenceCertificates.length18
  · exact OMA.DigitDifferenceCertificates.length19
  · exact OMA.DigitDifferenceCertificates.length20
  · exact OMA.DigitDifferenceCertificates.length21
  · exact OMA.DigitDifferenceCertificates.length22
  · exact OMA.DigitDifferenceCertificates.length23
  · exact OMA.DigitDifferenceCertificates.length24
  · exact OMA.DigitDifferenceCertificates.length25
  · exact OMA.DigitDifferenceCertificates.length26
  · exact OMA.DigitDifferenceCertificates.length27
  · exact OMA.DigitDifferenceCertificates.length28
  · exact OMA.DigitDifferenceCertificates.length29
  · exact OMA.DigitDifferenceCertificates.length30
  · exact OMA.DigitDifferenceCertificates.length31
  · exact OMA.DigitDifferenceCertificates.length32
  · exact OMA.DigitDifferenceCertificates.length33
  · exact OMA.DigitDifferenceCertificates.length34
  · exact OMA.DigitDifferenceCertificates.length35
  · exact OMA.DigitDifferenceCertificates.length36
  · exact OMA.DigitDifferenceCertificates.length37
  · exact OMA.DigitDifferenceCertificates.length38
  · exact OMA.DigitDifferenceCertificates.length39
  · exact OMA.DigitDifferenceCertificates.length40
  · exact OMA.DigitDifferenceCertificates.length41
  · exact OMA.DigitDifferenceCertificates.length42
  · exact OMA.DigitDifferenceCertificates.length43
  · exact OMA.DigitDifferenceCertificates.length44
  · exact OMA.DigitDifferenceCertificates.length45
  · exact OMA.DigitDifferenceCertificates.length46
  · exact OMA.DigitDifferenceCertificates.length47
  · exact OMA.DigitDifferenceCertificates.length48
  · exact OMA.DigitDifferenceCertificates.length49
  · exact OMA.DigitDifferenceCertificates.length50
  · exact OMA.DigitDifferenceCertificates.length51
  · exact OMA.DigitDifferenceCertificates.length52
  · exact OMA.DigitDifferenceCertificates.length53
  · exact OMA.DigitDifferenceCertificates.length54
  · exact OMA.DigitDifferenceCertificates.length55
  · exact OMA.DigitDifferenceCertificates.length56
  · exact OMA.DigitDifferenceCertificates.length57
  · exact OMA.DigitDifferenceCertificates.length58
  · exact OMA.DigitDifferenceCertificates.length59
  · exact OMA.DigitDifferenceCertificates.length60
  · exact OMA.DigitDifferenceCertificates.length61
  · exact OMA.DigitDifferenceCertificates.length62
  · exact OMA.DigitDifferenceCertificates.length63
  · exact OMA.DigitDifferenceCertificates.length64
  · exact OMA.DigitDifferenceCertificates.length65
  · exact OMA.DigitDifferenceCertificates.length66
  · exact OMA.DigitDifferenceCertificates.length67
  · exact OMA.DigitDifferenceCertificates.length68
  · exact OMA.DigitDifferenceCertificates.length69
  · exact OMA.DigitDifferenceCertificates.length70
  · exact OMA.DigitDifferenceCertificates.length71
  · exact OMA.DigitDifferenceCertificates.length72
  · exact OMA.DigitDifferenceCertificates.length73
  · exact OMA.DigitDifferenceCertificates.length74
  · exact OMA.DigitDifferenceCertificates.length75
  · exact OMA.DigitDifferenceCertificates.length76
  · exact OMA.DigitDifferenceCertificates.length77
  · exact OMA.DigitDifferenceCertificates.length78
  · exact OMA.DigitDifferenceCertificates.length79
  · exact OMA.DigitDifferenceCertificates.length80
  · exact OMA.DigitDifferenceCertificates.length81
  · exact OMA.DigitDifferenceCertificates.length82
  · exact OMA.DigitDifferenceCertificates.length83
  · exact OMA.DigitDifferenceCertificates.length84
  · exact OMA.DigitDifferenceCertificates.length85
  · exact OMA.DigitDifferenceCertificates.length86
  · exact OMA.DigitDifferenceCertificates.length87
  · exact OMA.DigitDifferenceCertificates.length88
  · exact OMA.DigitDifferenceCertificates.length89
  · exact OMA.DigitDifferenceCertificates.length90
  · exact OMA.DigitDifferenceCertificates.length91
  · exact OMA.DigitDifferenceCertificates.length92
  · exact OMA.DigitDifferenceCertificates.length93
  · exact OMA.DigitDifferenceCertificates.length94
  · exact OMA.DigitDifferenceCertificates.length95
  · exact OMA.DigitDifferenceCertificates.length96
  · exact OMA.DigitDifferenceCertificates.length97
  · exact OMA.DigitDifferenceCertificates.length98
  · exact OMA.DigitDifferenceCertificates.length99
  · exact OMA.DigitDifferenceCertificates.length100

