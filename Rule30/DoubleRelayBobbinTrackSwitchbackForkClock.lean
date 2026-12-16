import Rule30.DoubleRelayBobbinTrackSwitchbackForkStock

/-! Starting on a raw pin, follow the next port chosen by the physical
answer. The western schedule fixes the round dates. It contains neither
the choice of site nor the 22-tick adjustment within a round. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def origin (w : Waits) (i : Nat) (b : Bool) : Nat → Nat
  | 0 => left b+27757
  | n+1 => origin w i b n+spanOf w (i+n)
def anchor (w : Waits) (i : Nat) (b : Bool) (n : Nat) :=
  origin w i b n+41082*w (i+n)
def value (w : Waits) (i : Nat) (x : Row) (b : Bool) : Nat → Bool
  | 0 => x (site b)
  | n+1 =>
    let v := value w i x b n
    run x (anchor w i b n+due v) (site v)
def time (w : Waits) (i : Nat) (x : Row) (b : Bool) (n : Nat) :=
  anchor w i b n+due (value w i x b n)
def pin (w : Waits) (i : Nat) (x : Row) (b : Bool) (n : Nat) :=
  site (value w i x b n)

variable {w : Waits} {j : Nat}

theorem follow (a : Open w j x b) (n : Nat) :
    Service w (j+n) (run x (origin w j b n)) (value w j x b n) := by
  induction n with
  | zero => exact opened a
  | succ n ih =>
    rw [origin,value]
    simp only [anchor,Nat.add_assoc,run_add]
    have f := next ih
    unfold query at f
    rw [run_add] at f
    exact f

theorem contactAt (a : Open w j x b) (n : Nat) :
    Open w (j+n+1) (run x (time w j x b n)) (value w j x b n) := by
  have p := openPin (follow a n)
  rw [time,anchor,Nat.add_assoc (origin _ _ _ _),run_add]
  exact p

theorem choice (w : Waits) (j : Nat) (x : Row) (b : Bool) (n : Nat) :
    value w j x b (n+1)=run x (time w j x b n) (pin w j x b n) := by
  rw [value];rfl

theorem covers (w : Waits) (j : Nat) (b : Bool) {t : Nat} (u : left b+27757≤t) :
    ∃n,origin w j b n≤t ∧ t<origin w j b (n+1) := by
  induction u with
  | refl =>
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [origin,origin,spanOf]
    omega
  | @step t _ ih =>
    obtain ⟨n,l,h⟩ := ih
    by_cases q : t+1<origin w j b (n+1)
    · exact ⟨n,by omega,q⟩
    refine ⟨n+1,by omega,?_⟩
    rw [origin,spanOf]
    omega

theorem advance (w : Waits) (j : Nat) (b : Bool) (n : Nat) :
    anchor w j b (n+1)=anchor w j b n+124199+41082*w (j+n+1) := by
  rw [anchor,anchor,origin,spanOf,←Nat.add_assoc j n 1]
  omega

theorem farther (w : Waits) (j : Nat) (b : Bool) (s : n<m) :
    anchor w j b n+124199≤anchor w j b m := by
  change n+1≤m at s
  induction s with
  | refl => rw [advance];omega
  | step _ ih => rw [advance];omega

theorem interval (w : Waits) (j : Nat) (x : Row) (b : Bool) (n : Nat) :
    time w j x b n+124177+41082*w (j+n+1)≤time w j x b (n+1) ∧
    time w j x b (n+1)≤time w j x b n+124221+41082*w (j+n+1) := by
  rw [time,time,advance]
  have q : ∀v,95846≤due v ∧ due v≤95868 := by decide
  have := q (value w j x b n)
  have := q (value w j x b (n+1))
  omega

theorem unbounded (w : Waits) (rise : ∀n,n≤w n) (j : Nat) (x : Row) (b : Bool) (k : Nat) :
    ∀n,k≤n → time w j x b n+k<time w j x b (n+1) := by
  intro n l
  have := (interval w j x b n).1
  have := rise (j+n+1)
  omega

theorem detect (a : Open w j x b) (d : Bool) (t : Nat) :
    mark d x t ↔ ∃n u,t=anchor w j b n+u ∧ pair (value w j x b n) u := by
  constructor
  · intro f
    have q : left b+27757≤t := Nat.le_of_not_lt (fun z=>
      quiet a d z (blockClip (opened a)).1 f)
    obtain ⟨n,l,h⟩ := covers w j b q
    rw [origin] at h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [mark,Beacon.Long.shift] at f
    obtain ⟨g,p⟩ := (idle (follow a n) d (by omega : r<spanOf w (j+n))).mp f
    exact ⟨n,_,by unfold anchor;omega,p⟩
  rintro ⟨n,u,rfl,p⟩
  rw [anchor,Nat.add_assoc,mark,Beacon.Long.shift]
  have l : u<124199 := by unfold pair at p;split at p <;> omega
  apply (idle (follow a n) d (by unfold spanOf;omega :
      41082*w (j+n)+u<spanOf w (j+n))).mpr
  exact ⟨by omega,by rwa [Nat.add_sub_cancel_left]⟩

end Rule30.TrackChime.Switchback.Fork
