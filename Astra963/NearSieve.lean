module

public import Astra963.NearFirst
public import Astra963.NearRank
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Squarefree

/-! A squarefree sieve for the two types of lists. Only the early
lists force an odd multiple, in which case 2 can be omitted. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset ArithmeticFunction

inductive Kind | early | last
deriving DecidableEq

namespace Kind

def step : Kind → ℕ | early => 2 | last => 1
def off : Kind → ℤ | early => 1 | last => 0
def ok (o : Kind) (k : ℤ) : Prop := o = last ∨ k % 2 = 1
instance (o : Kind) (k : ℤ) : Decidable (o.ok k) := by unfold ok; infer_instance

def alpha : Kind → ℝ | early => 898/1000 | last => 773/1000

lemma step_pos (o : Kind) : 0 < o.step := by cases o <;> decide
lemma step_le (o : Kind) : o.step ≤ 2 := by cases o <;> decide
lemma alpha_le (o : Kind) : 773/1000 ≤ o.alpha := by cases o <;> norm_num [alpha]
lemma alpha_pos (o : Kind) : 0 < o.alpha := lt_of_lt_of_le (by norm_num) o.alpha_le

def primes (o : Kind) (S : Finset ℕ) :=
  (S.biUnion Nat.primeFactors).filter (fun p => o = last ∨ p ≠ 2)

def sieve (o : Kind) (S : Finset ℕ) := ∏ p ∈ o.primes S, p

variable {o : Kind} {S : Finset ℕ} {p x e : ℕ}

lemma prime (hp : p ∈ o.primes S) : Nat.Prime p := by
  obtain ⟨x,_,h⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  exact Nat.prime_of_mem_primeFactors h

lemma factors (o : Kind) (S : Finset ℕ) : (o.sieve S).primeFactors = o.primes S :=
  Nat.primeFactors_prod fun _ h => prime h

lemma squarefree (o : Kind) (S : Finset ℕ) : Squarefree (o.sieve S) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hne => ?_)
    (fun _ hp => (prime hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime hp) (prime hq)).mpr hne)

lemma nz (o : Kind) (S : Finset ℕ) : o.sieve S ≠ 0 := (o.squarefree S).ne_zero

lemma sieve_odd (he : e ∣ o.sieve S) : o = last ∨ e%2=1 := by
  by_cases h : 2 ∣ e
  · have hm : 2 ∈ (o.sieve S).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h.trans he,o.nz S⟩
    rw [factors] at hm
    exact Or.inl ((mem_filter.mp hm).2.resolve_right (by simp))
  right
  omega

end Kind

def common (A x : ℕ) (q k : ℤ) := ((A.gcd x).gcd q.natAbs).gcd k.natAbs

variable {S : Finset ℕ} {o : Kind} {x y e A : ℕ} {q k : ℤ}

lemma common_dvd :
    e ∣ common A x q k ↔ e ∣ A ∧ e ∣ x ∧ (e:ℤ) ∣ q ∧ (e:ℤ) ∣ k := by
  simp only [common,Nat.dvd_gcd_iff,Int.natCast_dvd,and_assoc]

lemma common_pos (ha : A ≠ 0) (x : ℕ) (q k : ℤ) : 0 < common A x q k :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)))

lemma prim_excludes (hy : y ∈ S) (hy' : 0 < y) (hk : o.ok k)
    (hc : common (o.sieve S) y q k = 1)
    (he : 1 < e) (hd : e ∣ y) (hq : (e:ℤ) ∣ q) (hm : (e:ℤ) ∣ k) : False := by
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have hp' : (p:ℤ) ∣ e := Int.natCast_dvd_natCast.mpr hpe
  have hpk : (p:ℤ) ∣ k := hp'.trans hm
  have h₀ : o = Kind.last ∨ p ≠ 2 := by
    rcases hk with h|h
    · exact .inl h
    right
    rintro rfl
    norm_num at hpk
    omega
  have hP : p ∈ o.primes S := mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨y,hy,Nat.mem_primeFactors.mpr ⟨hp,hpe.trans hd,hy'.ne'⟩⟩,h₀⟩
  have hl : p ∣ common (o.sieve S) y q k := common_dvd.mpr
    ⟨dvd_prod_of_mem _ hP,hpe.trans hd,hp'.trans hq,hpk⟩
  rw [hc] at hl
  exact hp.ne_one (Nat.eq_one_of_dvd_one hl)

def mu (e : ℕ) : ℝ := (moebius e : ℤ)

lemma mu_le (e : ℕ) : |mu e| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n:=e))

lemma prim_indicator (ha : A ≠ 0) (x : ℕ) (q k : ℤ) :
    (if common A x q k = 1 then 1 else 0 : ℝ) =
    ∑ e ∈ A.divisors, if e ∣ x ∧ (e:ℤ) ∣ q ∧ (e:ℤ) ∣ k then mu e else 0 := by
  have he : (common A x q k).divisors =
      A.divisors.filter (fun e => e ∣ x ∧ (e:ℤ) ∣ q ∧ (e:ℤ) ∣ k) := by
    ext i
    simp [Nat.mem_divisors, common_dvd,ha,(common_pos ha x q k).ne']
  rw [← sum_filter,← he]
  unfold mu
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  split <;> simp

def rho (A x : ℕ) : ℝ := ∑ e ∈ (A.gcd x).divisors, mu e / (e:ℝ)^2

lemma rho_sum (ha : A ≠ 0) (x : ℕ) :
    rho A x = ∑ e ∈ A.divisors, if e ∣ x then mu e / (e:ℝ)^2 else 0 := by
  have he : (A.gcd x).divisors = A.divisors.filter (· ∣ x) := by
    ext i
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff,ha,(Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero ha)).ne']
  rw [rho,he,sum_filter]

lemma rho_prod (ha : Squarefree A) (x : ℕ) :
    rho A x = ∏ p ∈ (A.gcd x).primeFactors, (1 - 1/(p:ℝ)^2) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => 1/(n:ℝ)^2,by simp⟩
  have hf : IsMultiplicative f := by
    rw [IsMultiplicative.iff_ne_zero]
    constructor
    · change 1/(↑(1:ℕ):ℝ)^2 = 1
      simp
    intro m n _ _ _
    change 1/(↑(m*n):ℝ)^2 = (1/(m:ℝ)^2)*(1/(n:ℝ)^2)
    rw [Nat.cast_mul,mul_pow,div_mul_div_comm,one_mul]
  have hh := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf
    (ha.squarefree_of_dvd (Nat.gcd_dvd_left A x))
  refine Eq.trans ?_ hh.symm
  apply sum_congr rfl
  intro p _
  change mu p / (p:ℝ)^2 = mu p * (1/(p:ℝ)^2)
  ring

end Astra963.Near
