import Rule30.GridRevisitMajorityInstruction
import Rule30.HiddenTileFirCore

/-!
One uninterrupted computation from zero. Every completed instruction exposes a zero test, with no dependence on the remaining operands.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Script
variable {p q : List Op} {u : Input}

def port (m : Nat) := 72+246*m
def date (m : Nat) := 33+168*m
def center (m : Nat) := 39+78*m
def blank : Tape := fun _=>false
def raw (p : List Op) (u : Input) := Logic.init (Signed.stock p u blank)
def image (p : List Op) (u : Input) := Rec.concat (steps (raw p u) 8) (port p.length+1) blank
def row (p : List Op) (u : Input) : Row :=
  HiddenTile.Fir.view (RingScan.row (image p u)) (-↑(center p.length))

theorem size (m : Nat) : port m=date m+center m := by unfold port date center;omega

theorem outside (p : List Op) (u : Input) (i : Int)
    (l : i< -↑(date p.length) ∨ ↑(center p.length)<i) : row p u i=false := by
  have g := size p.length
  rw [row,HiddenTile.Fir.view,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega)];rfl

theorem ray (p : List Op) (u : Input) (t : Nat) (l : j≤port p.length) :
    Rule30.run (row p u) t (↑(center p.length)+↑t-↑j)=steps (raw p u) (8+t) j := by
  have b : ∀i<port p.length+1,image p u i=steps (raw p u) 8 i := fun _ e => if_pos e
  have a := Machine.Fixed.tickSame b t j (by omega)
  have y := congrFun (run_eq (image p u) t) j
  rw [atTime,Cascade.frame,a,←steps_add] at y
  rw [row,HiddenTile.Fir.view_run,HiddenTile.Fir.view,←y]
  congr 1
  omega

theorem join (p q : List Op) (u : Input) (s : Tape) :
    Signed.stock (p++q) u s=
      Signed.stock p u (Signed.stock q (fun i=>u (i+p.length)) s) := by
  induction p generalizing u with
  | nil => rfl
  | cons o p ih =>
    rw [List.cons_append,Signed.stock,ih,Signed.stock]
    have e : (fun i=>tailIn u (i+p.length))=(fun i=>u (i+(o::p).length)) := by
      funext i
      simp [tailIn,Nat.add_assoc]
    rw [e]

theorem stage (q : List Op) (l : Safe p u 0) :
    Holds (raw (p++q) u) (port p.length) (2*(3+14*p.length)+value p u 0) ∧
    raw (p++q) u (port p.length)=false := by
  rw [raw,join]
  let v := Signed.stock q (fun i=>u (i+p.length)) blank
  obtain ⟨g,f⟩ := Logic.initRun (Signed.stock p u v)
  have z := execute (p:=p) (c:=3) (k:=0) (n:=72) (by decide) g l f
  refine ⟨z.1,(congrFun z.2 0).trans ?_⟩
  cases q with
  | nil => rfl
  | cons o q => exact o.clear _ _

private theorem base (s : Tape) (m : Nat) : fillTrace (stack m) s 0=s 0 := by
  have e (v : Tape) : fillTrace Ripple.history v 0=v 0 := by
    simp only [show Ripple.history=[cold,hot,hot,warm,cold,hot,hot,warm,hot,cold,cold,hot] by rfl,
      fillTrace,Rail.fill]
    cases v 0 <;> decide +kernel
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stack,Twin.train,fill_append,e]
    exact ih

theorem probe {c : Nat} (h : Holds x n (2*c+k)) (v : x n=false) :
    steps x (12*c+5) n=decide (0<k) := by
  obtain ⟨e,d⟩ := Signed.delay (j:=c) h (rfl : drop x n=drop x n)
  have z := congrFun d 0
  rw [base,drop,drop,Nat.add_zero,v] at z
  rw [steps_add,contact e,z,Bool.false_xor]

theorem read (q : List Op) (l : Safe p u 0) (j : Nat) (e : 2*j≤value p u 0) :
    Rule30.run (row (p++q) u) (date p.length+12*j) (78*↑q.length+12*↑j)=
      decide (2*j<value p u 0) := by
  obtain ⟨h,v⟩ := stage q l
  rw [show 2*(3+14*p.length)+value p u 0=
      2*(3+14*p.length+j)+(value p u 0-2*j) by omega] at h
  have y := probe h v
  rw [show 78*↑q.length+12*↑j=↑(center (p++q).length)+↑(date p.length+12*j:Nat)-
      (↑(port p.length):Int) by unfold center date port;rw [List.length_append];omega,
      ray _ _ _ (show port p.length≤port (p++q).length by unfold port;rw [List.length_append];omega),
      show 8+(date p.length+12*j)=12*(3+14*p.length+j)+5 by unfold date;omega,y]
  simp;omega

theorem positive (q : List Op) (l : Safe p u 0) :
    Rule30.run (row (p++q) u) (date p.length) (78*↑q.length)=decide (0<value p u 0) := by
  simpa using read q l 0 (Nat.zero_le _)

theorem answer (l : Safe p u 0) :
    Rule30.run (row p u) (date p.length) 0=decide (0<value p u 0) := by
  simpa using positive [] l

private theorem pair {v : Trace}
    (e : v=digits "102212002" ∨ v=digits "210202002" ∨ v=digits "002212002")
    (a : trace (steps x 9) n 9=v) : steps x 9 n=(x n ^^ decide (v≠digits "102212002")) := by
  have z := congrFun (Repeat.before x n 9) 0
  rw [a,drop,Nat.add_zero] at z
  rcases e with rfl | rfl | rfl <;>
    simp only [show digits "102212002"=[warm,cold,hot,hot,warm,hot,cold,cold,hot] by rfl,
      show digits "210202002"=[hot,warm,cold,hot,cold,hot,cold,cold,hot] by rfl,
      show digits "002212002"=[cold,cold,hot,hot,warm,hot,cold,cold,hot] by rfl,
      fillTrace, Rail.fill, drop,Nat.add_zero] at z <;>
    cases l : x n <;> rw [l] at z <;> exact z.trans (by decide +kernel)

theorem second (h : Holds x n k) : steps x 9 n=(x n ^^ decide (k<2)) := by
  unfold Holds at h
  by_cases e : k<2
  · rw [decide_eq_true e]
    rcases (show k=0∨k=1 by omega) with rfl | rfl
    · have r : Future x n ((digits "210202002").reverse++digits "22") := h.mark.future
      exact pair (Or.inr (Or.inl rfl)) (Live.split r).1
    · have r : Future x n ((digits "002212002").reverse++digits "020") := h.mark.future
      exact pair (Or.inr (Or.inr rfl)) (Live.split r).1
  · rw [decide_eq_false e]
    rw [show k/2=1+(k/2-1) by omega] at h
    have r : Future x n ((digits "102212002").reverse++digits "220") := h.pulses.split.1
    exact pair (Or.inl rfl) (Live.split r).1

theorem probeTwo {c : Nat} (h : Holds x n (2*c+k)) (v : x n=false) :
    steps x (12*c+9) n=decide (k<2) := by
  obtain ⟨e,d⟩ := Signed.delay (j:=c) h (rfl : drop x n=drop x n)
  have z := congrFun d 0
  rw [base,drop,drop,Nat.add_zero,v] at z
  rw [steps_add,second e,z,Bool.false_xor]

theorem endPair (q : List Op) (l : Safe p u 0) (j : Nat) (e : 2*j≤value p u 0) :
    Rule30.run (row (p++q) u) (date p.length+12*j+4) (78*↑q.length+12*↑j+4)=
      decide (value p u 0<2*j+2) := by
  obtain ⟨h,v⟩ := stage q l
  rw [show 2*(3+14*p.length)+value p u 0=
      2*(3+14*p.length+j)+(value p u 0-2*j) by omega] at h
  have y := probeTwo h v
  rw [show 78*↑q.length+12*↑j+4=↑(center (p++q).length)+↑(date p.length+12*j+4:Nat)-
      (↑(port p.length):Int) by unfold center date port;rw [List.length_append];omega,
      ray _ _ _ (show port p.length≤port (p++q).length by unfold port;rw [List.length_append];omega),
      show 8+(date p.length+12*j+4)=12*(3+14*p.length+j)+9 by unfold date;omega,y]
  simp;omega

theorem lowDigit (q : List Op) (l : Safe p u 0) (j : Nat) (e : j=value p u 0/2) :
    Rule30.run (row (p++q) u) (date p.length+12*j) (78*↑q.length+12*↑j)=
      bit (value p u 0) := by
  rw [read _ l j (by omega),bit]
  simp;omega

end Script
end Signed

end Rule30.Grid.Revisit.Majority
