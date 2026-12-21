import Rule30.GridRevisitMajorityHigherShiftPhase
import Rule30.Locality

/-!
A pair follows the ordinary oscillator until its first set bit.
Each digit is delivered by the oscillator's western cell. The
eastern cell holds the OR of the earlier digits. One further
normal beat latches the new flag. The whole word is preserved
in the time-ordered sequence of these local events.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal (Digit Tape send)
open Diagonal.Packets (readAt)
open LampStop.Borrow (localStep later)
open HiddenTile.Relay (put)
open Triple (failed)
set_option maxHeartbeats 700000
set_option Elab.async false

def stream : List Bool → Tape → Tape
  | [],_,0 => (true,true)
  | [],f,i+1 => f i
  | a::_,_,0 => (!a,true)
  | _::_,_,1 => (true,true)
  | _::w,f,i+2 => stream w f i

def found (w : List Bool) := w.any id
def age (w : List Bool) := 2*w.length
def broken (x : Row) (p : Int) (t : Nat) := failed (run x t) (p-↑t)

structure Line (x : Row) (p : Int) (q : Digit) (f : Tape) : Prop where
  pair : (x p,x (p+1))=q
  supply : readAt x (p-1)=f

def Ready (x : Row) (p : Int) (b : Bool) (w : List Bool) (f : Tape) :=
  Line x p (false,!b) (stream w f)

def Mid (x : Row) (p : Int) (a b : Bool) (w : List Bool) (f : Tape) :=
  Line x p (a,b) (series 1 (stream w f))

variable {x : Row} {p : Int} {q : Digit} {a b c d : Bool} {u w v : List Bool} {f : Tape}

theorem Line.next (h : Line x p q f) :
    Line (step x) (p-1) (send (f 0) q) (fun i => f (i+1)) := by
  constructor
  · have z := localStep x p 0
    rw [h.supply,show readAt x (p+1) 0=q by simpa [readAt,run] using h.pair] at z
    simpa only [readAt,Nat.zero_add,Int.natCast_zero,Int.natCast_one,run,show p+1-1=p by omega,
      show p-1+1=p by omega] using z
  funext i
  have r := later x (p-1) 1 i
  rw [h.supply,Nat.add_comm] at r
  exact r

theorem Line.beat (h : Line x p q f) :
    failed x p ↔ f 0≠(true,true) := by
  have z := h.next.pair
  rw [show p-1+1=p by omega] at z
  rw [failed,z,show (x p || x (p+1))=(q.1 || q.2) by
      rw [←h.pair]]
  exact (by decide : ∀a b c d : Bool,
    send (a,b) (c,d)≠(false,!(c || d)) ↔ (a,b)≠(true,true)) _ _ _ _

theorem Ready.first (h : Ready x p b (a::w) f) :
    Mid (step x) (p-1) a b w f := by
  have g := Line.next h
  have e : send (stream (a::w) f 0) (false,!b)=(a,b) := by cases a <;> cases b <;> rfl
  have r : (fun i => stream (a::w) f (i+1))=series 1 (stream w f) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [series,if_neg (by omega),Nat.add_sub_cancel];rfl
  rw [e,r] at g
  exact g

theorem Ready.event (h : Ready x p b (a::w) f) : failed x p ↔ a=true := by
  rw [Line.beat h,stream]
  cases a <;> decide

theorem Mid.second (h : Mid x p a b w f) : Ready (step x) (p-1) (a || b) w f := by
  have g := Line.next h
  have e : send (series 1 (stream w f) 0) (a,b)=(false,!(a || b)) := by cases a <;> cases b <;> rfl
  have r : (fun i => series 1 (stream w f) (i+1))=stream w f := by
    funext i
    rw [series,if_neg (by omega),Nat.add_sub_cancel]
  rw [e,r] at g
  exact g

theorem Mid.ordinary (h : Mid x p a b w f) : ¬failed x p := fun z=>(Line.beat h).mp z rfl

theorem Mid.write (h : Mid x p a b w f) (c : Bool) : Mid (put x p c) p c b w f := by
  constructor
  · rw [put,put,if_pos rfl,if_neg (by omega)]
    exact congrArg (fun q : Digit => (c,q.2)) h.pair
  funext i
  have z (j : Int) (e : j+↑i<p) : run (put x p c) i j=run x i j :=
    light_cone fun k _ l=>if_neg (by omega)
  rw [←h.supply,readAt,readAt,z _ (by omega),z _ (by omega)]

theorem Ready.advance (h : Ready x p b (a::w) f) :
    Ready (run x 2) (p-2) (a || b) w f := by
  rw [show p-2=p-1-1 by omega]
  exact h.first.second

theorem Ready.cut (h : Ready x p b (u++w) f) :
    Ready (run x (age u)) (p-↑(age u)) (found u || b) w f := by
  induction u generalizing x p b with
  | nil =>
    rw [show age []=0 from rfl,show found []=false from rfl,Int.natCast_zero,Int.sub_zero,
      Bool.false_or]
    exact h
  | cons a u ih =>
    rw [List.cons_append] at h
    have z := ih h.advance
    rw [age,List.length_cons,show 2*(u.length+1)=2+age u by unfold age;omega,run_add,
      show p-↑(2+age u:Nat)=p-2-↑(age u) by omega,
      show (found (a::u) || b)=(found u || (a || b)) by
        rw [found,List.any_cons,found];simp [Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]]
    exact z

theorem Ready.release (h : Ready x p b [] f) :
    Line (step x) (p-1) (false,b) f := by
  have g := Line.next h
  rw [show send (stream [] f 0) (false,!b)=(false,b) by cases b <;> rfl] at g
  exact g

theorem Ready.exit (h : Ready x p b w f) :
    Line (run x (age w+1)) (p-↑(age w+1:Nat)) (false,found w || b) f := by
  have z := (Ready.cut (u:=w) (w:=[]) (by rw [List.append_nil];exact h :
    Ready x p b (w++[]) f)).release
  rw [run,show p-↑(age w+1:Nat)=p-↑(age w)-1 by omega]
  exact z

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
