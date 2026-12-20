import Rule30.BobbinLogicReturnCallsBase25Law
import Rule30.BobbinLogicReturnCallsAgesDirectForm

/-! A necessary test for an embedded controller. The surrounding
words may differ between the two active inputs. The output phases
are unrestricted. The middle copy need only survive normalization. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
open Action (below)
open Ages.Fold (root image SendsTo translate)
open Base25.Switch (trail wait output)
set_option Elab.async false
set_option maxRecDepth 20000

def first (b : Bool) : Digit := if b then 3 else 0
def fixed (b : Bool) := (trail (some b)).tail
def core (b : Bool) (w : Tape) := below (Normal.move (first b) w) (fixed b)
def finish (b : Bool) (q : Nat) (w : Tape) := below (core b w) (wait q++[1,0])

theorem normalized (b : Bool) (q : Nat) (c : Tape) :
    image (below c (Base25.Switch.output (some b) q))=finish b q (image c) := by
  have h : Base25.Switch.output (some b) q++[0]=first b::(fixed b++(wait q++[1,0])) := by
    rw [Base25.Switch.output,List.append_assoc,List.append_assoc]
    cases b <;> rfl
  change below (below c (Base25.Switch.output (some b) q)) [0]=_
  rw [←Action.below.append,h,below,translate,Action.below.append];rfl

def inside (a v : Tape) := ∃(d : Digit) (x y : Tape),v=x++Normal.move d a++y

theorem necessary {b : Bool} {q : Nat} {c s t e : Tape}
    (h : SendsTo (Base25.Switch.output (some b) q) c e (s++c++t)) :
    inside (image c) (finish b q (image c)) := by
  rw [←normalized,h.2.value]
  refine ⟨root s,image s,(send (root (s++c)) t).ones,?_⟩
  have j : image (s++c)=image s++Normal.move (root s) (image c) := by
    unfold image root
    rw [send.append,translate (send 0 s).write c]
    rfl
  rw [image,send.append]
  exact congrArg (· ++ (send (root (s++c)) t).ones) j

theorem bound {a v : Tape} (h : inside a v) : a.length≤v.length := by
  obtain ⟨d,x,y,rfl⟩ := h
  simp only [List.length_append,Normal.move,List.length_map]
  omega

def path : Tape → Tape → Tape
  | [],w => w
  | p::s,w => path s (Exact.sendFast p w).ones

theorem path_ok (s w : Tape) : path s w=below w s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih => rw [path,below,Exact.sendFast.eq,ih]

def trace (b : Bool) (w : Tape) := path (fixed b) (Normal.move (first b) w)

theorem trace_ok (b : Bool) (w : Tape) : trace b w=core b w := path_ok _ _

def short : Tape := [1,0,1,2,1,0,1,2,1]

theorem quiet (w : Tape) (h : w=[] ∨ w=short) (q : Nat) :
    below w (wait q)=w := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have a : below w [0,0]=w := by rcases h with rfl|rfl <;> rfl
    rw [wait,Action.rep,←wait,Action.below.append,a,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
