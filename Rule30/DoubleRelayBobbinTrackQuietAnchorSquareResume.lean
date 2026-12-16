import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareFree

/-! Under a common retry budget the capture precedes the
next two raw commands. A capture edit reroutes the second
command and reverses the stationary alarm. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

open HiddenTile.Ivy

def budget := 2^98

def state (n : Nat) (w : Word) (x y : Bool) :=
  hands source (56*(n+2)) (view n w x y) (span n)
def nextAt (n : Nat) (w : Word) (x y : Bool) :=
  commandTime (span n) (state n w x y) budget
def held (n : Nat) (w : Word) (x y : Bool) :=
  advance source (span n) (state n w x y) false
def sendAt (n : Nat) (w : Word) (x y : Bool) :=
  commandTime (span n+1) (held n w x y) budget
def lane (n t : Nat) := clock.tap (span n+1)+↑t+Station.shiftBy (span n) (contact n)

theorem margin (n : Nat) : contact n<2^(span n)*(5+8*budget) := by
  have t := Nat.mul_le_mul_left stride (capacity n).1
  rw [show stride*(2*power n)=2*(stride*power n) by ac_rfl,relation,Nat.pow_add] at t
  rw [contact,base,Nat.pow_add,budget]
  have h := Nat.two_pow_pos (span n)
  omega

theorem payload (n : Nat) : (Fifo.table source (span n+1)).length=32 := by
  have h : (span n+1)%8=1 := by unfold span;omega
  have e : Fifo.cursor source (span n+1)=⟨1,by decide⟩ := Fin.ext h
  rw [Fifo.table,e];rfl

variable {n : Nat} {w : Word} (l : w∈family n) (x y : Bool)
local notation "K" => span n
local notation "T" => contact n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => codeBit n x y
local notation "U" => before n w x y
include l
local notation "R" => nextAt n w x y
local notation "S" => sendAt n w x y
local notation "E" => edited (n:=n) (w:=w) x y

theorem flags :
    bit source (List.length W) (board W) K=false ∧
    bit source (List.length W) (board W) (K+1)=D := by
  rw [exact_bits,exact_bits,Fifo.tick,tape l]
  unfold weight codeBit
  generalize (which n).a=a
  generalize (which n).b=b
  cases a <;> cases b <;> cases x <;> cases y <;> constructor <;> rfl

theorem resumed :
    R=Anchor.command source (List.length W) (board W) K budget ∧
    S=Anchor.command source (List.length W) (board W) (K+1) budget := by
  rw [nextAt,sendAt,held,state,view,←widthAt l x y,Station.same _ _ _ _ (by omega : K≤K+2)]
  constructor
  · rfl
  rw [Anchor.command,hands]
  exact congrArg (fun x => commandTime (K+1) (advance source K
    (hands source (List.length W) (board W) K) x) budget) (flags l x y).1.symm

theorem interval : U<T ∧ T<R ∧ R<S ∧ run Z R (lane n R)=false ∧ run Z S (pos n S)=D := by
  have g : T<R := by
    rw [nextAt,command_formula]
    exact Nat.lt_of_lt_of_le (margin n) (Nat.le_add_left _ _)
  obtain ⟨h,e⟩ := resumed l x y
  refine ⟨previous l x y,g,?_,?_,?_⟩
  · rw [h,e]
    exact strict _ _ _ _ (Nat.lt_succ_self _)
  · rw [h]
    exact (Station.retained W K T _ _ (Int.le_of_lt (clock.decrease (K+1)))).trans
      ((reads _ _ _ _).trans (flags l x y).1)
  rw [e,onRay]
  exact (reads _ _ _ _).trans (flags l x y).2

theorem steered :
    run E (R-T) (lane n R)=false ∧ run E (S-T) (pos n S)= !D := by
  obtain ⟨_,v,r,xh,yh⟩ := interval l x y
  have g : pos n R<lane n R := by
    have h : clock.tap (K+2)<clock.tap (K+1) := clock.decrease (K+1)
    unfold pos lane Station.shiftBy Station.cutAt
    omega
  have e : run E (S-T) (pos n S)= !run Z S (pos n S) :=
    Bool.eq_not_of_ne (fringe (n:=n) (w:=w) x y (show T≤S by omega)).1
  rw [yh] at e
  exact ⟨((fringe (n:=n) (w:=w) x y (Nat.le_of_lt v)).2 _ g).trans xh,e⟩

theorem dispatch :
    let q := held n w x y
    let x0 := run Z S (pos n S)
    let y0 := run E (S-T) (pos n S)
    (advance source (K+1) q x0).extent=q.extent+(if D then 32 else 0) ∧
    (advance source (K+1) q y0).extent=q.extent+(if D then 0 else 32) ∧
    (Watched.alarm.eventually E ↔ ¬Watched.alarm.eventually Z) := by
  dsimp only
  rw [(interval l x y).2.2.2.2,(steered l x y).2]
  have c := causal l x y
  refine ⟨?_,?_,c⟩ <;> cases D <;> simp [advance,payload]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
