import Rule30.TransitFetchEncode

/-!
A selector supplies either a specified binary stream or its
complement. The choice is one literal at launch. The carrier
travels at speed one to the left, with a constant high neighbor.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)
open Spool (wire)

def atRay (t j : Nat) := wire t+(j:Int)
def lane (x : Row) (t j : Nat) := frame x t (atRay t j)
def phase (u : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => u t
def prep (u : Nat → Bool) (i : Nat) :=
  decide (i%2=1) && (phase u (i/2) ^^ u (i/2))

variable {x : Row} {k t j : Nat} {u : Nat → Bool}

theorem advance (x : Row) (t j : Nat) :
    lane x (t+1) (j+2)=localRule (lane x t j) (lane x t (j+1)) (lane x t (j+2)) := by
  unfold lane atRay wire
  rw [HeadPilot.tick]; congr 2 <;> omega

theorem parts (h : Ready x (prep u) k) (l : 2*t+2≤k) :
    frame x t (wire (t+1))=(phase u t ^^ u t) ∧
    frame x t (wire (t+1)+1)=false := by
  have a := h _ (show 2*t+1<k by omega)
  have b := h _ (show 2*t<k by omega)
  rw [slot,prep,show (2*t+1)/2=t by omega,show (2*t+1)%2=1 by omega,
    show cell (2*t+1)=wire (t+1) by unfold cell wire;omega] at a
  rw [slot,prep,show 2*t/2=t by omega,show 2*t%2=0 by omega,
    show cell (2*t)=wire (t+1)+1 by unfold cell wire;omega] at b
  exact ⟨a,b⟩


theorem signal (h : Ready x (prep u) k) (l : 2*t≤k) :
    lane x t 0=(x (-2) ^^ phase u t) := by
  induction t with
  | zero => simp [lane,atRay,wire,Ruler.origin,phase]
  | succ t ih =>
    obtain ⟨p,q⟩ := parts h (by omega : 2*t+2≤k)
    rw [lane,atRay,Int.natCast_zero,Int.add_zero,HeadPilot.tick,p,q,
      show wire (t+1)+2=atRay t 0 by unfold atRay wire;omega,
      ←lane,ih (by omega),phase,localRule]
    cases x (-2) <;> cases phase u t <;> cases u t <;> decide

theorem side (h : Ready x (prep u) k) (l : 2*(t+1)≤k) :
    lane x (t+1) 1=(lane x t 0 || lane x t 1) := by
  have g := (parts h (by omega : 2*t+2≤k)).2
  rw [lane,atRay,Int.natCast_one,HeadPilot.tick,g,
    show wire (t+1)+1+1=atRay t 0 by unfold atRay wire;omega,
    show wire (t+1)+1+2=atRay t 1 by unfold atRay wire;omega,
    ←lane,←lane,localRule,Bool.false_xor]

def lead (u : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => u i

theorem high (h : Ready x (prep (lead u)) k) (l : 2*(t+2)≤k) :
    lane x (t+2) 1=true := by
  induction t with
  | zero =>
    rw [side h l,side h (by omega),signal h (by omega),signal h (by omega),
      phase,phase,lead]
    cases x (-2) <;> simp
  | succ t ih =>
    rw [side h l,ih (by omega),Bool.or_true]

theorem input (h : Ready x (prep (lead u)) k) (l : 2*(t+3)≤k) :
    lane x (t+3) 1=true ∧ lane x (t+3) 2=(!(x (-2) ^^ u t)) := by
  refine ⟨high (t:=t+1) h l,?_⟩
  rw [advance x (t+2) 0,signal h (by omega),high h (by omega),
    phase,lead,localRule,Bool.true_or,Bool.xor_true]

end Rule30.Transit.Fetch
