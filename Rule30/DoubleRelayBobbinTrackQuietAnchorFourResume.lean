import Rule30.DoubleRelayBobbinTrackQuietAnchorFourGenerated

/-! The common capture fits in a single gap between two ordinary
command blocks. After a common retry budget, the next two raw
heads are zero and the complement of the decision respectively. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Station
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

open HiddenTile.Ivy

def budget := 2^50
def state (n : Nat) (a b : Bool) :=
  hands source (input n a b).length (view n a b) (span n)
def nextAt (n : Nat) (a b : Bool) :=
  commandTime (span n) (state n a b) budget
def held (n : Nat) (a b : Bool) :=
  advance source (span n) (state n a b) false
def sendAt (n : Nat) (a b : Bool) :=
  commandTime (span n+1) (held n a b) budget
def lane (n t : Nat) := clock.tap (span n+1)+↑t+Station.shiftBy (span n) (contact n)

variable (n : Nat) (a b : Bool)
local notation "K" => span n
local notation "W" => input n a b
local notation "T" => contact n
local notation "U" => before n a b
local notation "Z" => installed n a b
local notation "D" => verdict n a b
local notation "R" => nextAt n a b
local notation "S" => sendAt n a b

theorem margin : T<2^K*(5+8*budget) := by
  have e := (location n).1
  rw [power,Nat.pow_succ] at e
  rw [contact,base,Nat.pow_add,budget]
  have h := Nat.two_pow_pos K
  omega

theorem flags :
    bit source (List.length W) (board W) K=false ∧
    bit source (List.length W) (board W) (K+1)= !D := by
  rw [exact_bits,exact_bits,Fifo.tick,input,generated,verdict]
  generalize polarity n=z
  cases z <;> cases a <;> cases b <;> constructor <;> rfl

theorem resumed :
    R=Anchor.command source (List.length W) (board W) K budget ∧
    S=Anchor.command source (List.length W) (board W) (K+1) budget := by
  rw [nextAt,sendAt,held,state,view,Station.same _ _ _ _ (by omega : K≤K+2)]
  constructor
  · rfl
  rw [Anchor.command,hands]
  exact congrArg (fun x => commandTime (K+1) (advance source K
    (hands source (List.length W) (board W) K) x) budget) (flags n a b).1.symm

theorem interval :
    U<T ∧ T<R ∧ R<S ∧ run Z R (lane n R)=false ∧ run Z S (pos n S)= !D := by
  have g : T<R := by
    rw [nextAt,command_formula]
    exact Nat.lt_of_lt_of_le (margin n) (Nat.le_add_left _ _)
  obtain ⟨h,e⟩ := resumed n a b
  refine ⟨previous n a b,g,?_,?_,?_⟩
  · rw [h,e]
    exact strict _ _ _ _ (Nat.lt_succ_self _)
  · rw [h]
    exact (Station.retained W K T _ _ (Int.le_of_lt (clock.decrease (K+1)))).trans
      ((reads _ _ _ _).trans (flags n a b).1)
  rw [e,onRay]
  exact (reads _ _ _ _).trans (flags n a b).2

theorem steered :
    run (edited n a b) (R-T) (lane n R)=false ∧
    run (edited n a b) (S-T) (pos n S)=D := by
  obtain ⟨_,l,r,x,y⟩ := interval n a b
  have g : pos n R<lane n R := by
    have h : clock.tap (K+2)<clock.tap (K+1) := clock.decrease (K+1)
    unfold pos lane Station.shiftBy Station.cutAt
    omega
  have e : run (edited n a b) (S-T) (pos n S)= !run Z S (pos n S) :=
    Bool.eq_not_of_ne (fringe n a b (show T≤S by omega)).1
  rw [y,Bool.not_not] at e
  exact ⟨((fringe n a b (Nat.le_of_lt l)).2 _ g).trans x,e⟩

theorem payload : (Fifo.table source (K+1)).length=32 := by
  have h : (K+1)%8=1 ∨ (K+1)%8=5 := by unfold span;omega
  rcases h with h|h
  · have e : Fifo.cursor source (K+1)=⟨1,by decide⟩ := Fin.ext h
    rw [Fifo.table,e];rfl
  have e : Fifo.cursor source (K+1)=⟨5,by decide⟩ := Fin.ext h
  rw [Fifo.table,e];rfl

theorem dispatch :
    let q := held n a b
    let w := run Z S (pos n S)
    let v := run (edited n a b) (S-T) (pos n S)
    (advance source (K+1) q w).extent=q.extent+(if D then 0 else 32) ∧
    (advance source (K+1) q v).extent=q.extent+(if D then 32 else 0) := by
  dsimp only
  rw [(interval n a b).2.2.2.2,(steered n a b).2]
  cases D <;> simp [advance,payload]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
