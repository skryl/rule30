import Rule30.QueueDialCantorCalendar

/-! Every candidate rank and phase carries an ordinary moving Track execution from the initial command onward. The target time is met exactly by ten-cell visits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


variable (P w : Word) (h j t : Nat)

theorem ready (l : j≤h) (u : t<143) : Binary.Loaded (runner P w h j t) (program P) :=
  loaded _ (layout P w h) w _ _ rfl (window h l u)

theorem rank : (runner P w h j t).tap (j+1)=address P w h j := tap _ _ _ _ _ _

theorem view (k : Nat) (a : live (program P) w k) :
    (runner P w h j t).row (elapsed (program P) w k)=frame (row P w h) (instant P w h j t k) := by
  rw [installed]
  exact active _ (layout P w h) w (slot j t) (waitAt h j) k a

theorem header (l : j≤h) (u : t<143) (i : Nat) (g : i<(raw (program P)++w).length) :
    let r := (runner P w h j t).d+↑i
    frame (row P w h) (slot j t) r=(raw (program P)++w)[i] ∧
    frame (row P w h) (instant P w h j t 0) r=(raw (program P)++w)[i] := by
  intro r
  have z := view P w h j t 0 (fun _ e => False.elim (by omega))
  have y : elapsed (program P) w 0=0 := Nat.sub_self _
  rw [y,Clock.zero] at z
  rw [←z,installed]
  exact physical (boost P w h) (layout P w h) w _ (waitAt h j) rfl (window h l u) i g

private theorem apart (v : Word) (s z : Nat) (b : s<z) :
    Choir.base v s+v.length+2*s≤Choir.base v z := by
  induction z with
  | zero => omega
  | succ z ih =>
    change _≤(Choir.pack v (z+1)).length
    rw [Choir.pack,List.length_append,Choir.ink,List.length_ofFn,←Choir.base]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|g
    · omega
    have := ih g;omega

theorem separate (k v : Nat) (b : slot j t<slot k v) :
    (runner P w h j t).d+↑(raw (program P)++w).length+2*↑(slot j t)≤(runner P w h k v).d := by
  have z := apart (raw (program P)++w) _ _ b
  change Choir.here (layout P w h) w (slot j t)+_+_≤Choir.here (layout P w h) w (slot k v)
  unfold Choir.here Choir.slot
  have q : (layout P w h).p=program P := rfl
  rw [q]
  omega

theorem reading (k : Nat) (a : live (program P) w k) :
    ∀n v,parse (runner P w h j t) (raw (program P)).length (frame (row P w h) (instant P w h j t k)) n v=true ↔
      k=n ∧ v=tapeAt (program P) w k := by
  rw [installed]
  exact parsed (boost P w h) (layout P w h) w (slot j t) (waitAt h j) k a

theorem motion (l : j≤h) (u : t<143) (k : Nat) (a : live (program P) w (k+1)) :
    ∃s,0<s ∧ (∀d,Move (runner P w h j t) (shape (program P)) (frame (row P w h) (instant P w h j t k)) d ↔ d=s) ∧
      instant P w h j t k+pace P w h*s=instant P w h j t (k+1) := by
  rw [installed]
  exact advance (boost P w h) (layout P w h) w _ (waitAt h j) rfl (window h l u) k a

theorem appointment (l : j≤h) :
    instant P w h j t j=delay P w h+slot j t ↔ tapeAt (program P) w j=ten := by
  have g : age j ten=epoch j := by rw [age,Track.Timing.ten_body,Nat.mul_comm];rfl
  rw [instant,factor,Nat.add_comm _ (slot j t),Nat.add_left_cancel_iff]
  constructor
  · intro z
    have d := Nat.eq_of_mul_eq_mul_left (large P w h j l).1 z
    have y : age j (tapeAt (program P) w j)=age j ten := by rw [g];have := offset h j l;omega
    rw [age,age] at y
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y
    exact Binary.injective _ _ (by omega)
  intro e
  rw [e,g,offset h j l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
