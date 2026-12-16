import Rule30.QueueDialChorusClock

/-! The common addresses form a physical source prefix, so a whole protected interval of ranks can be prepared using one reference prefix independent of the label. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

open Collision (flags)

theorem stockWidth (w : Word) : (stock w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (Collision.input b++stock w).length=_
    rw [List.length_append,List.length_cons,ih,Nat.mul_succ,Nat.add_comm (4*w.length)]
    rfl

theorem area {w : Word} {d i : Nat} (l : i<2^d) (p : true∈w) :
    4*2^d≤(now w (atBlock w d i)).tape.length := by
  obtain ⟨r,u,v,z,f,e⟩ := locate l p
  have k : train (u++true::v)=train u++train (true::v) := join token u _
  rw [atBlock,←e,Nat.mul_add,more,generation,f,k,grow]
  change 4*2^d≤(train (true::v)++train (fan 1 u)).length
  have a := quantity u
  have b := fanSize w r
  have c : 0<ones w := List.count_pos_iff.mpr p
  have h := Nat.le_mul_of_pos_right (2^r) c
  have q := Nat.pow_le_pow_right (by decide : 0<2) (show d≤r by omega)
  rw [f,List.length_append] at b
  rw [List.length_append,trainSize,trainSize,fanSize]
  omega

theorem band {w : Word} {d : Nat} (p : true∈w) (m i : Nat)
    (l : i+m≤2^d) : (now w (atBlock w d i)).tape.take (4*m)=flags m := by
  induction m generalizing i with
  | zero => simp [flags]
  | succ m ih =>
    have q : i<2^d := by omega
    have a := area q p
    obtain ⟨v,e⟩ := present q p
    change now w (atBlock w d i)=_ at e
    rw [e] at a
    change 4*2^d≤(mark++v).length at a
    rw [List.length_append,show mark.length=4 from rfl] at a
    have z := ih (i+1) (by omega)
    rw [show atBlock w d (i+1)=atBlock w d i+4 by unfold atBlock spot;omega,
      more,e,Collision.copy] at z
    change (v++mark++mark).take (4*m)=_ at z
    rw [List.append_assoc,List.take_append_of_le_length (by omega)] at z
    rw [e,flags]
    change (mark++v).take (4*(m+1))=_
    rw [show 4*(m+1)=mark.length+4*m by rw [show mark.length=4 from rfl];omega,
      List.take_append,z]

def early (w : Word) (d : Nat) := atBlock w (d+6) 0+1
def late (w : Word) (d : Nat) := atBlock w (d+6) 48+2
def fixed : Word := true::true::false::flags 47

theorem room (d : Nat) : 64≤2^(d+6) :=
  Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤d+6)

theorem prefixLength : fixed.length=191 := by decide

theorem prefixTape {w : Word} (p : true∈w) (d : Nat) :
    ∃v : Word,(now w (early w d)).tape=fixed++v := by
  let y := (now w (atBlock w (d+6) 0)).tape
  have k := band (d:=d+6) p 48 0 (by have := room d;omega)
  have e : y=flags 48++y.drop (4*48) :=
    (List.take_append_drop ..).symm.trans (by change y.take _++_= _;rw [show y.take _=flags 48 from k])
  refine ⟨y.drop (4*48),?_⟩
  rw [early,more]
  change (Siren.after _ 1).tape=_
  generalize hs : now w (atBlock w (d+6) 0)=s
  change (now w (atBlock w (d+6) 0)).tape=_ at e
  rw [hs] at e
  cases s with
  | mk f t =>
    change t=_ at e
    rw [e];rfl

theorem indices (w : Word) (d : Nat) :
    (stock w).length+9≤early w d ∧ early w d+193=late w d := by
  have k := Nat.lt_two_pow_self (n:=w.length+8+(d+6)+w.length-1)
  have e : 2^(w.length+8+(d+6)+w.length-1)≥2^(d+6) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold early late atBlock spot peak
  rw [stockWidth,show w.length+8+(d+6)+w.length=(w.length+8+(d+6)+w.length-1)+1 by omega,Nat.pow_succ]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
