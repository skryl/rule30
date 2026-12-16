import Rule30.CompassQueueFlareReelTwinPressWave

/-! One fixed low/high schedule for both occupancies. Two opening contacts are retimed to avoid a collision between an opening state and the new high strobe. The decoder uses the same four columns over three ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def dictionary (u : Nat) : Cfg :=
  match u with
  | 0xdb5 => high [false,false,false,false,false]
  | 0xff7 => high [true,false,false]
  | 0x77f => high [false,false,true,false,false]
  | 0x759 => high [true,false,true]
  | 0x5db => low [false,false,false,false]
  | 0x7ff => low [false,false,false,true]
  | 0xf77 => low [false,true,false,false]
  | 0xb75 => low [false,true,false,true]
  | _ => Twin.opening u

def decode (x y z : Row) : Cfg :=
  if !y 2 && !z 2 then low [] else
  match tag x y z with
  | 0x165 => low [false,true,false,true]
  | 0x516 => high [true,false,true]
  | 0x116 => high [false,false,true]
  | 0x703 | 0x707 => low [false,true]
  | 0x770 => high [true]
  | 0x370 => high [false]
  | _ => dictionary (key x y z)

def read (f : Nat → Row) (t : Nat) := decode (f (t-2)) (f (t-1)) (f t)
def opening (j : Nat) := if j=3 then 8 else if j=4 then 9 else contact j
def head (j : Nat) := if j=3 then 13 else if j=4 then 3 else headSite j
def stamp (j : Nat) :=
  if j<8 then opening j else pairTime ((j-8)/2) + j%2
def inspect (f : Nat → Row) (j : Nat) := read f (stamp j)

theorem columns {x y z u v w : Row}
    (h : ∀s,s=2 ∨ s=7 ∨ s=9 ∨ s=21 → x s=u s ∧ y s=v s ∧ z s=w s) :
    decode x y z=decode u v w := by
  simp only [decode,key,tag,trio,nibble,
    (h 2 (by decide)).1,(h 2 (by decide)).2.1,(h 2 (by decide)).2.2,
    (h 7 (by decide)).1,(h 7 (by decide)).2.1,(h 7 (by decide)).2.2,
    (h 9 (by decide)).1,(h 9 (by decide)).2.1,(h 9 (by decide)).2.2,
    (h 21 (by decide)).1,(h 21 (by decide)).2.1,(h 21 (by decide)).2.2]

set_option maxHeartbeats 3000000 in
private theorem table : ∀a b : Bool,∀j : Fin 8,
    let t := opening j.val
    let y := source [a,b] j.val
    sameState (read (sample a b) t)=sameState y ∧
    y.tape.head?=some (sample a b t (head j.val)) := by decide +kernel

theorem bounds : ∀j : Fin 8,
    2≤opening j.val ∧ opening j.val≤15 ∧ 0≤head j.val ∧ head j.val≤21 := by
  decide +kernel

theorem early (a b : Bool) (h : j<8) :
    inspect (lane a b) j=source [a,b] j ∧
    (source [a,b] j).tape.head?=some (lane a b (opening j) (head j)) := by
  have w := table a b ⟨j,h⟩
  have g := bounds ⟨j,h⟩
  dsimp only at w g
  rw [inspect,stamp,if_pos h,exact_sample _ _ (by omega) (by omega) (by omega)]
  refine ⟨Eq.trans ?_ (injective w.1),w.2⟩
  apply columns
  intro i l
  exact ⟨exact_sample _ _ (by omega) (by omega) (by omega),
    exact_sample _ _ (by omega) (by omega) (by omega),
    exact_sample _ _ (by omega) (by omega) (by omega)⟩

private theorem table8 : ∀ a b : Bool,
    sameState (read (sample a b) 17)=sameState (low (live ([a,b].count true))) ∧
    (a≠b → trio (sample a b 16)=0) := by decide +kernel

theorem eight (a b : Bool) :
    read (lane a b) 17=low (live ([a,b].count true)) := by
  refine Eq.trans ?_ (injective (table8 a b).1)
  apply columns
  intro i l
  exact ⟨exact_sample _ _ (by decide) (by omega) (by omega),
    exact_sample _ _ (by decide) (by omega) (by omega),
    exact_sample _ _ (by decide) (by omega) (by omega)⟩

theorem previous (e : a≠b) : trio (lane a b 16)=0 := by
  rw [trio,exact_sample _ _ (by decide) (by decide) (by decide),
    exact_sample _ _ (by decide) (by decide) (by decide),
    exact_sample _ _ (by decide) (by decide) (by decide)]
  exact (table8 a b).2 e

theorem view_copy {g : Nat → Row} (h : ∀i,i≤t → g i=f i) : read g t=read f t := by
  rw [read,h _ (by omega),h _ (by omega),h _ (by omega)];rfl

theorem high_cut (f : Nat → Row) (s : Nat) :
    read (cut f s) (s+1)=decode (f (s+1-2)) (f s) (push (f (s+1))) := by
  rw [read,Nat.add_sub_cancel,untouched _ (by omega),untouched _ (by omega),pressed]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press
