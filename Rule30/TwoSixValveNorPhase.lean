import Rule30.TwoSixValveNorGate

/-!
While the scanner discovers the next pair of scratch addresses,
keep observing the previous output's occurrence divider. Admit
the new gate on the first matching carry after discovery. The old
prefix survives independently of the length of this preparation.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Track (Line Found First)
open Arithmetic (Tape)

def phase (s : Board) (z : Line) (i a : Nat) : Tape := fun k =>
  Learn.clock (Pipe.live s (z.sites (i-1))) i a (k-a)

def Armed (s : Board) (z : Line) (i a b : Nat) :=
  First (phase s z i a) (max a (z.now+Track.distance z)) b

variable {s : Board} {z : Line} {i a b n k : Nat}

theorem returns (h : Calibrated s) (f : Found s (i+2) z) :
    phase s z i a k=true ↔ 2^i ∣ k-a := by
  rw [phase,f.taps h (by omega),Learn.clock_exact h]

theorem arm (h : Calibrated s) (f : Found s (i+2) z) (a : Nat) :
    ∃ b, Armed s z i a b := by
  let c := max a (z.now+Track.distance z)
  let x := a+2^i*c
  have b : c≤x := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_add_left _ _)
  have q : phase s z i a x=true := (returns h f).mpr ⟨c,Nat.add_sub_cancel_left ..⟩
  let g : Tape := fun t => phase s z i a (c+t)
  obtain ⟨k,e,t⟩ := Scout.least (x:=g) ⟨x-c,by unfold g;rw [Nat.add_sub_of_le b];exact q⟩
  refine ⟨c+k,Nat.le_add_right ..,e,?_⟩
  intro j l p
  obtain ⟨m,f0⟩ := Nat.exists_eq_add_of_le l
  subst j
  exact t m (by unfold c at *;omega)

theorem Armed.kept (h : Calibrated s) (f : Found s (i+2) z) (e : Armed s z i a b)
    (l : k<i) : cell s b k=cell s a k := by
  have a0 := e.1
  obtain ⟨d,g⟩ := (returns h f).mp e.2.1
  rw [show b=a+2^i*d by omega]
  exact Archive.steady h l a d

theorem Armed.dates (h : Calibrated s) (f : Found s (i+2) z) (e : Armed s z i a b) :
    let p := max a (z.now+Track.distance z)
    p≤b ∧ b<p+2^i := by
  have a0 := e.1
  refine ⟨a0,?_⟩
  dsimp only
  obtain ⟨d,g⟩ := (returns h f).mp e.2.1
  by_cases q : d=0
  · rw [q,Nat.mul_zero] at g
    have := Nat.two_pow_pos i
    omega
  have k := Nat.two_pow_pos i
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q
  rw [Nat.mul_succ] at g
  apply Nat.lt_of_not_ge
  intro bad
  have z0 := e.2.2 (a+2^i*v) (by omega) (by omega)
  have z1 := (returns (a:=a) h f).mpr (show 2^i ∣ a+2^i*v-a from ⟨v,Nat.add_sub_cancel_left ..⟩)
  exact Bool.noConfusion (z0.symm.trans z1)

end Rule30.Two.Six.Valve.Nor
