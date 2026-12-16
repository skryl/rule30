import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectStation

/-! Two physical pulses on the original trajectory after all K
literal commands. The second pulse has a width-only date and
position. Its full-polarity recurrence is a raw Rule 30 equality. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

def opening (n : Nat) (w : Word) (x y : Bool) :=
  date source (input n w x y).length (board (input n w x y)) 1 1

def trigger (n : Nat) := tick n-2^(k n+2)
def delay (n : Nat) (r : Nat) := 2^(k n+3)*r

variable {n : Nat} {w : Word} (l : w∈packets n) (x y : Bool)
local notation "K" => k n
local notation "T" => tick n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => result n x y
local notation "U" => opening n w x y
local notation "P" => trigger n
include l

theorem rank : Station.horizon source W 1=K := by
  rw [input,Square.rank,label l];rfl

theorem tape : line source W K=Weave.input (copies (weight (settings n) x y)) := by
  rw [input,←label l]
  exact Square.generated _ _ _ _

theorem prior : U<P ∧ P<T ∧ P+2^(K+2)=T := by
  have h : visit source (List.length W) (board W) 1=K := rank l x y
  have a : age 0 W+U=2^(K+1)*(Anchor.shift K+number
      (Weave.input (copies (weight (settings n) x y)))+4*1) := by
    change age 0 W+time (visit source (List.length W) (board W) 1)
      (hands source (List.length W) (board W) (visit source (List.length W) (board W) 1)) 1=_
    rw [h,←tape l x y]
    exact address (aligned source W K) 1
  have g : number (Weave.input (copies (weight (settings n) x y)))<2^96 :=
    Nat.lt_of_lt_of_le (Station.bound _) (Nat.pow_le_pow_right (by decide)
      (Square.maxSize _ _ _))
  have t : Anchor.shift K≤3 := by unfold Anchor.shift;split <;> decide
  have z : age 0 W+U+2^(K+2)<base n := by
    rw [a,Nat.pow_succ 2 (K+1),←Nat.mul_add,
      show base n=2^(K+1)*2^97 by rw [←Nat.pow_add];rfl]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have u := common l x y
  have p := Nat.two_pow_pos (K+2)
  unfold trigger
  omega

theorem original :
    run Z U (pos n U)= !D ∧ run Z P (pos n P)= !D ∧ run Z T (site n)=D := by
  have h : visit source (List.length W) (board W) 1=K := rank l x y
  refine ⟨?_,?_,sample l x y⟩
  · rw [onRay,←h]
    change Anchor.pulse source (List.length W) (board W) 1 1=_
    rw [input,packet,Four.source,exact_x,Square.steady]
    exact Square.eqBit _ _ _
  rw [onRay]
  have e := capture l x y
  rw [←(prior l x y).2.2,Station.antipode] at e
  rw [←e,Bool.not_not]

theorem emitted (r : Nat) :
    run Z (P+delay n r) (pos n (P+delay n r))= !D ∧
    run Z (T+delay n r) (pos n (T+delay n r))=D := by
  have e : run Z P (pos n P)= !D := (original l x y).2.1
  rw [onRay] at e
  exact ⟨(onRay x y _).trans ((periodic W (K+1) P r).trans e),
    (onRay x y _).trans ((periodic W (K+1) T r).trans (capture l x y))⟩

theorem earlier {i : Nat} (h : i<K) :
    let t := Anchor.command source (List.length W) (view n w x y) i 0
    t<U ∧ run Z t (clock.tap (i+1)+↑t+Station.shiftBy K T)=
      (line source W i).headD false := by
  have e : i<visit source (List.length W) (board W) 1 := by
    rw [show visit source (List.length W) (board W) 1=K from rank l x y]
    exact h
  have r := (inside source W 0 i (Nat.lt_succ_self 0) (Nat.zero_le _) e).2
  obtain ⟨g,u⟩ := Station.command W K T source (i:=i) (by omega) 0
  rw [exact_bits] at u
  exact ⟨g.symm ▸ r,u⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
