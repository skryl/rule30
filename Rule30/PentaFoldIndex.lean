import Rule30.PentaFoldWire
import Rule30.PentaTernPorts

/-! A fixed edge for each of the three child lanes of each Tern
contact. Their delays depend on the initial length only. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks pins)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def channel (w : Nat) := (pins p S)[w]?.getD none
def index (w i : Nat) := match channel p S w with
  | some a => Tern.port p S i a
  | none => 0
def arc (w i : Nat) : Arc :=
  ⟨⟨ticks p S,index p S w i,(Lab.route p S).large⟩,
    ticks p S*((Tern.start s).length+i)+w-3*index p S w i⟩

omit [DecidableEq Q] in
theorem long : 6≤(Tern.start s).length := by
  simp only [Tern.start,List.length_map,Triad.beginAt,Triad.encoded,
    Counter.input,Counter.block,Counter.middle,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem large : 10≤ticks p S := (Lab.route p S).large

theorem splitSlot (j w : Nat) (l : w<ticks p S) :
    (ticks p S*j+w)/ticks p S=j ∧ (ticks p S*j+w)%ticks p S=w := by
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.mul_add_mod,
    Nat.mod_eq_of_lt l,Nat.add_zero]
  trivial

theorem boundedIndex (h : Covers S) (w i : Nat) (b : i<3) : index p S w i<ticks p S := by
  rw [index]
  split
  · exact Tern.portBound h _ _ b _
  have := large p S;omega

theorem delta (h : Covers S) (w i : Nat) (b : i<3) :
    3*index p S w i<ticks p S*((Tern.start s).length+i)+w := by
  have t := Nat.mul_le_mul_left (ticks p S) (show 3≤(Tern.start s).length+i by
    have := long s;omega)
  have := boundedIndex p S h w i b
  omega

theorem valid (h : Covers S) (w i : Nat) (b : i<3) : Valid (arc p S s w i) :=
  ⟨boundedIndex p S h w i b,Nat.sub_pos_of_lt (delta p S s h w i b)⟩

theorem targetAt (h : Covers S) (w i : Nat) (b : i<3) (k : Nat) :
    target (arc p S s w i) k=ticks p S*((Tern.start s).length+3*k+i)+w := by
  have d := delta p S s h w i b
  simp only [target,arc,Line.block]
  rw [show (Tern.start s).length+3*k+i=(Tern.start s).length+i+k*3 by omega,
    Nat.mul_add (ticks p S) _ (k*3),←Nat.mul_assoc (ticks p S) k 3]
  omega

theorem separate (h : Covers S) (j w i k : Nat) (b : i<3) :
    ticks p S*j+w=target (arc p S s w i) k ↔ j=(Tern.start s).length+3*k+i := by
  rw [targetAt _ _ _ h _ _ b,Nat.add_right_cancel_iff]
  constructor
  · exact Nat.eq_of_mul_eq_mul_left (by have := large p S;omega)
  exact congrArg _

theorem common (w i t : Nat) :
    Rail.cue (arc p S s w i).line t=Rail.cue (Lab.route p S) t := by
  rw [Rail.whereAt,Rail.whereAt]
  rfl

end Rule30.Penta.Slant.Difference.Input.Fold
