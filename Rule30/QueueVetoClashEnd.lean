import Rule30.QueueVetoClashRows

/-! The exact end of the ordinary source computation, derived
from the pass identities. No installer or observer uses this
date. On disagreement a full-tape two-cycle persists. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open ForwardLoom.Bobbin.Fifo (stamp produced)
open HiddenTile.Ivy.Fifo (line table tick)

def finish (n : Nat) := 184905*n+6535
def stable (ps : Pairs) := finish ps.length-45*bad ps

variable (ps : Pairs)

theorem timeFive : stamp (input ps) 5=stage ps.length+480*ps.length+35-100*bad ps := by
  have m : line program (input ps) (stage ps.length)=children (second ps) := prepared ps
  have := (measure ps).1
  rw [stamp,timeFour,m,second,childrenAppend,childrenAppend,childrenAppend,
    List.length_append,List.length_append,List.length_append,
    (firstStep ps).amount,(lastStep ps).amount,markTwo.amount,silent,low,List.length_replicate]
  omega

theorem passFive : line program (input ps) (stamp (input ps) 5)=children (third ps) := by
  have e := produced (input ps) (stamp (input ps) 4)
  rw [ForwardLoom.Bobbin.Fifo.exact,(generations ps).2.1] at e
  exact e

theorem timeSix : stamp (input ps) 6=stable ps := by
  have := (measure ps).1
  rw [stamp,passFive,timeFive,third,childrenAppend,List.length_append,remain,depart,
    (runOn _).1.amount,(quietTwo _).amount,stable,finish,stage]
  omega

theorem passSix :
    line program (input ps) (stable ps)=children (many 2 (20*bad ps)) := by
  have e := produced (input ps) (stamp (input ps) 5)
  rw [ForwardLoom.Bobbin.Fifo.exact,(generations ps).2.2] at e
  rw [←timeSix]
  exact e

theorem exactEnd (t : Nat) :
    (current ps t).tape=[] ↔ same ps=true ∧ finish ps.length≤t := by
  change line program (input ps) t=[] ↔ _
  by_cases g : same ps=true
  · have d := (measure ps).2.mp g
    have f : line program (input ps) (stamp (input ps) 5)=low (5*(1+9*ps.length)) := by
      rw [passFive,third,remain,depart,d,Nat.mul_zero,Nat.sub_zero,
        show many 1 0=[] from rfl,List.nil_append,silent]
    have z : line program (input ps) (finish ps.length)=[] := by
      have a := passSix ps
      rw [stable,d,Nat.mul_zero,Nat.sub_zero] at a
      exact a
    constructor
    · intro h
      refine ⟨g,?_⟩
      let s := stamp (input ps) 5
      have b : s=stage ps.length+480*ps.length+35 := by
        unfold s;rw [timeFive,d];simp
      by_cases a : t<s
      · have v := ForwardLoom.Bobbin.blank _ _ (s-t) h
        rw [Nat.add_sub_of_le (Nat.le_of_lt a),show s=stamp (input ps) 5 from rfl,f] at v
        have q := congrArg List.length v
        rw [low,List.length_replicate,List.length_nil] at q
        omega
      have v : line program (input ps) s=low (5*(1+9*ps.length))++[] := by
        rw [List.append_nil];exact f
      have p : 5*(1+9*ps.length)≤t-s := by
        apply Nat.le_of_not_gt
        intro e
        have m := (ForwardLoom.Bobbin.offset _ _ _ _ (t-s) v
          (by rw [low,List.length_replicate];omega)).1
        rw [Nat.add_sub_of_le (by omega)] at m
        exact m h
      unfold finish;unfold stage at b;omega
    rintro ⟨_,l⟩
    have a := ForwardLoom.Bobbin.blank _ _ (t-finish ps.length) z
    rwa [Nat.add_sub_of_le l] at a
  exact iff_of_false (fun h => g ((halts ps).mp ⟨t,h⟩)) (fun h => g h.1)

theorem periodic (t : Nat) :
    line program (input ps) (stable ps+t+200*bad ps)=
      line program (input ps) (stable ps+t) := by
  induction t with
  | zero =>
    have a := produced (input ps) (stamp (input ps) 6)
    have b := produced (input ps) (stamp (input ps) 7)
    have e : turns (scan 0 (input ps)) 6=⟨0,many 1 (20*bad ps)⟩ := by
      rw [turns,(generations ps).2.2];exact (runOn _).2.run
    have g : turns (scan 0 (input ps)) 7=⟨0,many 2 (20*bad ps)⟩ := by
      rw [turns,e];exact (runOn _).1.run
    rw [ForwardLoom.Bobbin.Fifo.exact,e,timeSix,passSix,(runOn _).2.amount] at a
    have r : stamp (input ps) 7=stable ps+5*(20*bad ps) := by
      rw [stamp,timeSix,passSix,(runOn _).2.amount]
    rw [ForwardLoom.Bobbin.Fifo.exact,g,r,a,(runOn _).1.amount] at b
    rw [Nat.add_zero,show stable ps+200*bad ps=stable ps+5*(20*bad ps)+5*(20*bad ps) by omega,
      passSix]
    exact b
  | succ t ih =>
    have a (i : Nat) : table program (i+200*bad ps)=table program i := by
      change [ForwardLoom.Bobbin.P,Y,X,[false],ForwardLoom.Bobbin.Z][(i+200*bad ps)%5]! =
        [ForwardLoom.Bobbin.P,Y,X,[false],ForwardLoom.Bobbin.Z][i%5]!
      rw [show (i+200*bad ps)%5=i%5 by omega]
    rw [←Nat.add_assoc,show stable ps+t+1+200*bad ps=stable ps+t+200*bad ps+1 by omega,
      tick,tick,a,ih]

end Rule30.QueueVeto.Clash
