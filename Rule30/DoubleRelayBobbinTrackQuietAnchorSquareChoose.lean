import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareCorners

/-! Bounded calibration for the common exceptional corner. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
set_option Elab.async false


structure Gate where
  j : Nat
  k : Nat
  a : Bool
  b : Bool
  deriving Inhabited

def gates (n : Nat) : List Gate :=
  (List.range (n+1)).flatMap fun j => (List.range (n+1)).flatMap fun k =>
    [false,true].flatMap fun a => [false,true].map fun b => ⟨j,k,a,b⟩

theorem scope (n : Nat) (g : Gate) : g∈gates n ↔ g.j≤n ∧ g.k≤n := by
  rcases g with ⟨j,k,a,b⟩
  cases a <;> cases b <;> simp [gates,Nat.lt_succ_iff]

def accept (n : Nat) (f : Paint) (g : Gate) :=
  decide (2^(n+1)≤32*((n+1)*((n+1)*(labels n f g.j g.k g.a g.b).length)))

def phase (n p : Nat) (f : Nat → Paint) :=
  Odometer.first (fun i => (gates n).any (accept n (f i))) (2*p)

def gate (n : Nat) (f : Paint) := ((gates n).find? (accept n f)).getD default

variable {d p : Nat} {f : Nat → Paint}

theorem choice (n : Nat) (s : Sweep f) (t : Second f d) (a : Anti f p) (e : 2*d ∣ p) :
    ∃r≤2*p,∃g∈gates n,accept n (f r) g=true := by
  obtain ⟨i,l,j,v,k,u,h⟩ := conflict n s t a e
  obtain ⟨r,w,x,y,b⟩ := popular a i j k n
  refine ⟨r,by omega,⟨j,k,x,y⟩,(scope n _).mpr ⟨Nat.le_of_lt_succ v,Nat.le_of_lt_succ u⟩,
    decide_eq_true ?_⟩
  have z := Nat.le_trans h (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_left (n+1) b)))
  rw [show 32=4*8 by decide]
  dsimp only
  exact Nat.le_trans z (Nat.le_of_eq (by ac_rfl))

private theorem first {v : Nat → Bool} {m : Nat} (e : ∃j≤m,v j=true) :
    Odometer.first v m≤m ∧ v (Odometer.first v m)=true := by
  obtain ⟨l,b,h⟩ := Odometer.first_spec v m
  refine ⟨l,?_⟩
  cases t : v (Odometer.first v m)
  · obtain ⟨j,a,r⟩ := e
    have d := h t
    rcases Nat.eq_or_lt_of_le a with u|u
    · rw [d,←u,r] at t
      contradiction
    have z : v j=false := b j (by omega)
    exact False.elim (Bool.false_ne_true (z.symm.trans r))
  rfl


theorem choose (n : Nat) (s : Sweep f) (t : Second f d) (a : Anti f p) (e : 2*d ∣ p) :
    let i := phase n p f
    let g := gate n (f i)
    i≤2*p ∧ g.j≤n ∧ g.k≤n ∧
      2^(n+1)≤32*((n+1)*((n+1)*(labels n (f i) g.j g.k g.a g.b).length)) := by
  let v := fun i => (gates n).any (accept n (f i))
  obtain ⟨r,l,g,m,h⟩ := choice n s t a e
  obtain ⟨b,c⟩ := first (v:=v) ⟨r,l,List.any_eq_true.mpr ⟨g,m,h⟩⟩
  let i := phase n p f
  have p : ((gates n).find? (accept n (f i))).isSome :=
    List.find?_isSome.mpr (List.any_eq_true.mp c)
  obtain ⟨d,q⟩ := Option.isSome_iff_exists.mp p
  have fit := (scope n d).mp (List.mem_of_find?_eq_some q)
  have good := List.find?_some q
  have z : gate n (f i)=d := by rw [gate,q];rfl
  refine ⟨b,?_⟩
  dsimp only
  rw [z]
  exact ⟨fit.1,fit.2,of_decide_eq_true good⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
