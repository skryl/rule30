import Rule30.TransitFilmPass

/-!
Two physical samples per tick. The first is at the detector's current
site. The second is either one site to its right in the same row or
one ordinary tick later at the same site.
-/
namespace Rule30.Transit.Film
open Plan.Packed (ones)

structure Mark where
  later : Bool
  a : Bool
  b : Bool

namespace Mark

def dt (m : Mark) : Nat := m.later.toNat
def dx (m : Mark) : Int := 1-(m.dt:Int)

def hits (m : Mark) (x : Row) (t : Nat) (i : Int) :=
  run x t i=m.a ∧ run x (t+m.dt) (i+m.dx)=m.b

def seen (m : Mark) (r : Nat → Int) (F : Row → Prop) :=
  ∃ x, F x ∧ ∃ t, m.hits x t (r t)

def eqBits (N : Nat) (b : Bool) (x : Nat) := if b then x else x ^^^ ones N
def both (m : Mark) (N x y : Nat) := eqBits N m.a x &&& eqBits N m.b y

theorem eqBits_bit {i N : Nat} (h : i<N) (b : Bool) (x : Nat) :
    (eqBits N b x).testBit i=true ↔ x.testBit i=b := by
  cases b <;> simp [eqBits,Nat.testBit_xor,h]

theorem both_bit (m : Mark) {i N : Nat} (h : i<N) (x y : Nat) :
    (m.both N x y).testBit i=true ↔ x.testBit i=m.a ∧ y.testBit i=m.b := by
  rw [both,Nat.testBit_and,Bool.and_eq_true,eqBits_bit h,eqBits_bit h]

end Mark

def avoid (N : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => ones N
  | s::ss => (f s ^^^ ones N) &&& avoid N f ss

theorem avoid_bit {N i : Nat} (h : i<N) {f : Nat → Nat} {ss : List Nat}
    (a : ∀ s ∈ ss, (f s).testBit i≠true) : (avoid N f ss).testBit i=true := by
  induction ss with
  | nil => simp [avoid,h]
  | cons s ss ih =>
    have y := a s (by simp)
    have x := ih (fun u g => a u (by simp [g]))
    simp [avoid,Nat.testBit_and,Nat.testBit_xor,h,x,y]

/-- A single cut certifies an unavoidable reading on one of the given
silent physical orbits. The start and end inequalities can be very far
apart, and the crossing time is not bounded. -/
theorem cut {m : Mark} {r d : Nat → Int} {F : Row → Prop}
    {f : Nat → Nat → Nat} {ss : List Nat} {N B n : Nat}
    (pos : 0<N)
    (certificate : (Cut.mk N (fun k => avoid N (f k) ss) B).shut n=true)
    (start : d 0≤1) (walk : ∀ t, d t≤d (t+1) ∧ d (t+1)≤d t+2)
    (endpt : ∃ t, n≤d t)
    (witness : ∀ s ∈ ss, ∃ x, F x ∧
      ∀ t k : Nat, d t=k → k<n+2 → (f k s).testBit (t%N)=true → m.hits x t (r t)) :
    m.seen r F := by
  apply Classical.byContradiction
  intro h
  apply Cut.blocked pos certificate d start walk endpt
  intro t k e hk
  apply avoid_bit (Nat.mod_lt t pos)
  intro s g u
  obtain ⟨x,c,z⟩ := witness s g
  exact h ⟨x,c,t,z _ _ e hk u⟩

end Rule30.Transit.Film
