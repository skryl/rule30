import Rule30.PrizeDigits

/-!
The width-one instance of L. Hallee's Rule30Open.PeriodTwo.ChannelLanguage,
written using natural numbers for finite left halves. The right strip is
one bit with two independent exterior inputs per low/high cycle. The
unrestricted five-digit test is equivalent to exclusion of this channel.
Restricting the test to 596 modulo 4096 corresponds to a five-gap trigger.
-/

namespace Rule30.Center.ChannelOne
open Boundary Nested Alt

/-- The first step has a low center, the second a high center. -/
def step (w x y : Bool) := localRule true (localRule false w x) y

def Link (v w : Bool) := ∃ x y, w = step v x y

def Reach (n : Nat) (w : Bool) :=
  ∃ p : Nat → Bool, p n = w ∧ ∀ j < n, Link (p j) (p (j+1))

def InLimit (w : Bool) := ∀ n, Reach n w

def Compatible (r : Nat → Bool) (s : Nat) :=
  ∃ p : Nat → Bool, ∀ j ≥ s,
    InLimit (p j) ∧ Link (p j) (p (j+1)) ∧ p j = r j

theorem link_iff (v w : Bool) : Link v w ↔ (v = true → w = false) := by
  unfold Link
  decide +revert

/-- Both windows have predecessors at every depth. -/
theorem full (w : Bool) : InLimit w := by
  intro n
  refine ⟨fun i => if i = n then w else false,if_pos rfl,fun j hj => ?_⟩
  rw [link_iff]
  simp [show j ≠ n by omega]

theorem compatible_iff (r : Nat → Bool) (s : Nat) :
    Compatible r s ↔ ∀ j ≥ s, r j = true → r (j+1) = false := by
  constructor
  · rintro ⟨p,h⟩ j hj
    rw [← (h j hj).2.2,← (h (j+1) (by omega)).2.2]
    exact (link_iff _ _).mp (h j hj).2.1
  · intro apart
    exact ⟨r,fun j hj => ⟨full _,(link_iff _ _).mpr (apart j hj),rfl⟩⟩

/-- The channel convention starts with a high center. Depth one of
the left half is therefore high at every even tick. -/
def InX (l : Nat) := ∀ s, (orbit l (2*s)).testBit 0 = true

def response (l s : Nat) := !(orbit l (2*s+1)).testBit 0

/-- Width-one Q01Right in this encoding. A match may begin arbitrarily late. -/
def Q01Right := ∀ l : Nat, InX l → ¬∃ s, Compatible (response l) s

private theorem orbit_add (u a b : Nat) : orbit (orbit u a) b = orbit u (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [orbit,ih,← Nat.add_assoc,orbit]

variable {z l s : Nat} {r : Nat → Bool}

/-- Restart at the first matched low tick, retaining every later pair. -/
theorem reads_of_match (on : InX l) (h : Compatible (response l) s) :
    Reads (orbit l (2*s+1)) (fun k => response l (s+k)) := by
  constructor
  · intro k
    rw [orbit_add,show 2*s+1+2*k=2*(s+k)+1 by omega,response,Bool.not_not]
  · intro k
    rw [orbit_add,show 2*s+1+(2*k+1)=2*(s+k+1) by omega]
    exact on _
  · exact fun k => (compatible_iff _ _).mp h (s+k) (by omega)

/-- Conversely, one step changes the phase and drops response zero. -/
theorem match_of_reads (h : Reads z r) :
    InX (orbit z 1) ∧ Compatible (response (orbit z 1)) 0 := by
  have read (k : Nat) : response (orbit z 1) k = r (k+1) := by
    rw [response,orbit_add,show 1+(2*k+1)=2*(k+1) by omega,h.low,Bool.not_not]
  constructor
  · intro k
    rw [orbit_add,Nat.add_comm 1,h.high]
  · apply (compatible_iff _ _).mpr
    intro j _
    rw [read,read]
    exact h.apart _

/-- The scalar test over *all* inputs is exactly the width-one
channel question. Neither side is proved here. -/
theorem unrestricted_iff : Q01Right ↔ ∀ u : Nat, ∃ k, ¬Digit (orbit u (2*k)) := by
  constructor
  · intro excl u
    apply Classical.byContradiction
    intro none
    have keep (k : Nat) : Digit (orbit u (2*k)) :=
      Classical.byContradiction fun bad => none ⟨k,bad⟩
    obtain ⟨v,_,_,h⟩ := (digits_iff u).mp keep
    obtain ⟨on,match0⟩ := match_of_reads h
    exact excl _ on ⟨0,match0⟩
  · rintro escape u on ⟨j,matchj⟩
    have h := reads_of_match on matchj
    obtain ⟨k,bad⟩ := escape (orbit u (2*j+1) >>> 4)
    exact bad (h.digits k)

private theorem events {u : Nat} (pre : u % 4096 = 596) (k : Nat) (le : k ≤ 5) :
    orbit u (2*k) % 4 = 0 ↔ k = 0 ∨ k = 5 := by
  have base : ∀ j : Fin 6, orbit 596 (2*j.val) % 4 = 0 ↔ j.val = 0 ∨ j.val = 5 := by
    decide +kernel
  have pre' : u % 2^12 = 596 % 2^12 := pre
  have eq (m : Nat) (hm : m ≤ 12) : u % 2^m = 596 % 2^m := by
    rw [← Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 2 hm),pre',Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm)]
  have now : orbit u (2*k) % 4 = orbit 596 (2*k) % 4 :=
    (Digits.orbit_mod_iff (eq (2*k) (by omega)) 2).mpr (eq _ (by omega))
  rw [now]
  exact base ⟨k,by omega⟩

/-- The low twelve bits of the projection encode the five-gap trigger
in both directions. -/
theorem residue_iff (h : Reads z r) : (z >>> 4) % 4096 = 596 ↔ Gap r 1 5 := by
  constructor
  · intro pre
    have atK (k : Nat) (le : k ≤ 5) : r (k+1) = true ↔ k = 0 ∨ k = 5 :=
      (h.response k).symm.trans (events pre k le)
    refine ⟨by decide,(atK 0 (by decide)).mpr (Or.inl rfl),
      (atK 5 (by decide)).mpr (Or.inr rfl),fun j lo hi => ?_⟩
    apply Bool.eq_false_iff.mpr
    rw [Ne,← Nat.sub_add_cancel (by omega : 1 ≤ j),atK (j-1) (by omega)]
    omega
  · intro g
    have mod : z % 65536 = 9537 := h.residue_five (k:=0) g
    rw [Nat.shiftRight_eq_div_pow]
    omega

/-- The restricted scalar target excludes exactly the finite
low-phase starts that match the channel and have a five-gap starting
at any positive index. The match alone does not supply that gap. -/
theorem restricted_iff :
    (∀ u : Nat, u % 4096 = 596 → ∃ k, ¬Digit (orbit u (2*k))) ↔
    ∀ z r, Reads z r → ∀ j > 0, ¬Gap r j 5 := by
  constructor
  · intro escape u q h j pos g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have later := h.later k
    have gap : Gap (fun i => q (k+i)) 1 5 :=
      ⟨by decide,g.first,g.last,fun i lo hi => g.zeros _ (by omega) (by omega)⟩
    obtain ⟨t,bad⟩ := escape _ ((residue_iff later).mpr gap)
    exact bad (later.digits t)
  · intro excl u pre
    apply Classical.byContradiction
    intro none
    have keep (k : Nat) : Digit (orbit u (2*k)) :=
      Classical.byContradiction fun bad => none ⟨k,bad⟩
    obtain ⟨v,q,rfl,h⟩ := (digits_iff u).mp keep
    exact excl v q h 1 (by decide) ((residue_iff h).mp pre)

end Rule30.Center.ChannelOne
