import Rule30.DoubleRelayBobbinTrackRetryRailReader

/-! The four possible reads can be gathered in strict time order,
before committing any verdict. Only two are needed once the original
input has been consumed. No reading from an already passed block
is necessary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Sparse (State Credit specialize)
set_option Elab.async false

variable (p : CTS.Program) (r : Choices)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def nominal (n : Nat) (b : Bool) : State → Nat
  | .before f => if b then (specialize p n f).nominal else f.base
  | .after s => s.nominal

def contact (n : Nat) (z : State) (b : Bool) (c : Channel) :=
  whenAt p (index (3*n) c) (r n b c) (nominal p n b z+(Q).P*due (3*n) c)

structure Packet where
  firstHead : Bool
  secondHead : Bool
  firstLate : Bool
  secondLate : Bool
  deriving Repr

def gather (C : Column) (n : Nat) (z : State) : Packet :=
  ⟨C (contact p r n z false .head),C (contact p r n z true .head),
   C (contact p r n z false .late),C (contact p r n z true .late)⟩

def decode (h l : Bool) := if h then if l then none else some false else some true

def commit (n : Nat) (x : Packet) (c : Reader.Cursor) :=
  let out := decode x.secondHead x.secondLate
  (out,State.after (Reader.move Q (Reader.register p) (3*n) c out))

def process (n : Nat) (x : Packet) : State → Option Bool × State
  | .after c => commit p n x c
  | .before f =>
    match decode x.firstHead x.firstLate with
    | none => commit p n x (specialize p n f)
    | some b => (some b,.before (Sparse.charge p (3*n) f b))

theorem authentic (C : Column) (n : Nat) (z : State) :
    process p n (gather p r C n z) z=turn p r C n z := by
  cases z <;> rfl

theorem two (n : Nat) (s : Reader.Cursor) (x y : Packet)
    (h : x.secondHead=y.secondHead) (l : x.secondLate=y.secondLate) :
    process p n x (.after s)=process p n y (.after s) := by
  simp only [process,commit,h,l]

theorem order4 (a : Valid p r) (n : Nat) (z w : State) :
    contact p r n z false .head < contact p r n z true .head ∧
    contact p r n z true .head < contact p r n z false .late ∧
    contact p r n z false .late < contact p r n z true .late ∧
    contact p r n z true .late < contact p r (n+1) w false .head := by
  exact ⟨next_phase p _ _ _ (a n .head).1,
    next_tap p (a n .head).2 (j:=3*n+2) (by simp [index]) _ _ _,
    next_phase p _ _ _ (a n .late).1,
    next_tap p (a n .late).2 (j:=3*(n+1)+1) (by simp only [index];omega) _ _ _⟩

def endAt (n : Nat) := block p (D (3*n+2)+1)

theorem bounds (a : Valid p r) (n : Nat) (z : State) (b : Bool) (c : Channel) :
    block p (D (3*n+1))≤contact p r n z b c ∧ contact p r n z b c<endAt p n := by
  have t := calendar p (Valid.fits p r a n b c) (nominal p n b z+(Q).P*due (3*n) c)
  have v : D (3*n+1)<D (3*n+2) := Queue.Diagonal.rising p (by omega)
  have f := increasing p v
  have k : block p (D (3*n+1)+1)<block p (D (3*n+2)+1) :=
    increasing p (by omega)
  unfold contact endAt
  cases c <;> simp only [index] at * <;> omega

theorem disjoint (n : Nat) : endAt p n≤block p (D (3*(n+1)+1)) := by
  have v : D (3*n+2)<D (3*(n+1)+1) := Queue.Diagonal.rising p (by omega)
  unfold endAt
  by_cases h : D (3*n+2)+1=D (3*(n+1)+1)
  · rw [h];exact Nat.le_refl _
  exact Nat.le_of_lt (increasing p (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
