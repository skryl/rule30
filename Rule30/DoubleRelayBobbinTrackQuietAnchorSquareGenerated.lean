import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareDistinct

/-! The earlier first-generated pulse is read from the same installed
row. Changing that pulse inverts every synchronized repetition. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


theorem maxSize (g : Gate) (x y : Bool) :
    (Weave.input (copies (weight g x y))).length≤96 := by
  unfold weight
  generalize g.a=a
  generalize g.b=b
  decide +revert

theorem eqBit (g : Gate) (x y : Bool) :
    decide (copies (weight g x y)=[])= !corner g.a g.b x y := by
  cases a : corner g.a g.b x y
  · exact decide_eq_true ((gateValue _ _ _).mpr a)
  exact decide_eq_false (fun h => Bool.false_ne_true (((gateValue _ _ _).mp h).symm.trans a))

def before (n : Nat) (w : Word) (x y : Bool) :=
  date source (input n w x y).length (board (input n w x y)) 1 1

variable {n : Nat} {w : Word} (l : w∈family n) (x y : Bool)
local notation "K" => span n
local notation "T" => contact n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => codeBit n x y
local notation "U" => before n w x y
include l

theorem previous : U<T := by
  have k : visit source (List.length W) (board W) 1=K := indexAt l x y
  have h : age 0 W+U=2^(K+1)*(Anchor.shift K+number (Weave.input (copies (weight (which n) x y)))+4*1) := by
    change age 0 W+time (visit source (List.length W) (board W) 1)
      (hands source (List.length W) (board W) (visit source (List.length W) (board W) 1)) 1=_
    rw [k,←tape l x y]
    exact address (aligned source W K) 1
  have g : number (Weave.input (copies (weight (which n) x y)))<2^96 :=
    Nat.lt_of_lt_of_le (Station.bound _) (Nat.pow_le_pow_right (by decide)
      (show (Weave.input (copies (weight (which n) x y))).length≤96 from maxSize _ _ _))
  have t : Anchor.shift K≤3 := by unfold Anchor.shift;split <;> decide
  have z : age 0 W+U<base n := by
    rw [h,base,show K+98=K+1+97 by omega,Nat.pow_add 2 (K+1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have v := common l x y
  omega

theorem upTo {i : Nat} (h : i<K) :
    let t := Anchor.command source (List.length W) (view n w x y) i 0
    t<U ∧ run Z t (clock.tap (i+1)+↑t+Station.shiftBy K T)=
      (line source W i).headD false := by
  have e : i<visit source (List.length W) (board W) 1 := by
    rw [show visit source (List.length W) (board W) 1=K from indexAt l x y]
    exact h
  have r := (inside source W 0 i (Nat.lt_succ_self 0) (Nat.zero_le _) e).2
  obtain ⟨g,u⟩ := Station.command W K T source (i:=i) (by omega) 0
  rw [exact_bits] at u
  exact ⟨g.symm ▸ r,u⟩

theorem online (loss : Nat → Nat) :
    receiver source (List.length W) (view n w x y) loss 1=Anchor.prepared source W 2 ∧
    observe source (List.length W) (view n w x y) loss 1= !D := by
  have h : Station.horizon source W 1≤K := Nat.le_of_eq (indexAt l x y)
  refine ⟨Station.received _ _ _ _ loss h,?_⟩
  rw [view,Station.raw _ _ _ _ loss h,input,packet,Four.source,exact_x,steady]
  exact eqBit _ _ _

theorem pulseBefore :
    U<T ∧ run Z U (pos n U)= !D ∧ run Z T (site n)= !run Z U (pos n U) := by
  have k : visit source (List.length W) (board W) 1=K := indexAt l x y
  have e : run Z U (pos n U)= !D := by
    rw [onRay,←k]
    change pulse source (List.length W) (board W) 1 1=_
    rw [input,packet,Four.source,exact_x,steady]
    exact eqBit _ _ _
  exact ⟨previous l x y,e,by rw [e,sample l,Bool.not_not]⟩

def turnAt (n : Nat) (x : Row) (t : Nat) : Row :=
  fun i => if i=pos n t then !run x t i else run x t i

omit l in
theorem fringe {t u : Nat} (g : t≤u) :
    Rightmost (run (turnAt n Z t) (u-t)) (run Z u) (pos n u) := by
  have e : Rightmost (turnAt n Z t) (run Z t) (pos n t) := by
    refine ⟨by simp [turnAt,pos],fun i h => ?_⟩
    simp [turnAt,show i≠pos n t from Int.ne_of_gt h]
  have r := e.after (u-t)
  rw [←run_add,Nat.add_sub_of_le g,show pos n t+↑(u-t)=pos n u by unfold pos;omega] at r
  exact r

theorem retries (r : Nat) :
    let t := T+2^(K+3)*r
    run Z t (pos n t)=D ∧ run (turnAt n Z U) (t-U) (pos n t)= !D := by
  have h := previous l x y
  dsimp only
  have z : run Z (T+2^(K+3)*r) (pos n (T+2^(K+3)*r))=D :=
    (onRay x y _).trans ((periodic W (K+1) T r).trans (capture l x y))
  refine ⟨z,?_⟩
  have g := Bool.eq_not_of_ne (fringe (n:=n) (w:=w) x y (show U≤T+2^(K+3)*r by omega)).1
  rwa [z] at g

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
