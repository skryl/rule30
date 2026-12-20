import Rule30.GridRevisitClockRailParityInput
import Rule30.GridRevisitClockRailCounterRestartSync

/-!
A final conditional addition makes every positive input have a
positive upper part. The eleven-ray reset now tests the entire
integer, including one. The regular and the inhibited front start
at the same clock phase and are tested by the same physical ports.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Check
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
open Machine.Restart (pin bit)
open Cap (Layout Pulse)

def finish (v : List Op) := v++[Op.raiseOdd]
def delay (v : List Op) := 4+645*(v.length+1)
def buffer (v : List Op) := (delay v+119)/120
def length (v : List Op) := 22+905*(v.length+1)+11+713*buffer v
def result (v : List Op) (a : Bool) := value a.toNat v
def speedBit (v : List Op) (a : Bool) := bit (result v a)
def board (s : Nat) (v : List Op) (a : Bool) :=
  install s (code (finish v) (pin Race.tail)) a

def threshold (v : List Op) (e : Nat) := 33*buffer v+e
def offset (v : List Op) (e : Nat) := length v+203*threshold v e+7847-delay v
def begin (v : List Op) (e : Nat) := delay v+510*threshold v e+17588
def input (v : List Op) (a : Bool) (e : Nat) := Cap.close (board (offset v e) v a) 11 (begin v e)

theorem layout (v : List Op) (e : Nat) :
    Layout (offset v e) (length v) (delay v) 11 (begin v e) (threshold v e+36) (threshold v e) := by
  have d : delay v≤120*buffer v := by unfold buffer;omega
  have f : delay v%15=4 := by unfold delay;omega
  unfold begin offset threshold
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

variable {v : List Op} {a : Bool} {e : Nat}

theorem detects (i : Nat) : bit (Op.raiseOdd.eval i/2)=bit i := by
  have e : Op.raiseOdd.eval i/2=0 ↔ i=0 := by
    simp only [Op.eval,even]
    split <;> simp_all <;> omega
  apply Bool.eq_iff_iff.mpr
  simp [bit,e]

theorem sends (s : Nat) (h : Safe a.toNat v) (r : Nat) :
    Post (steps (snapshot (board s v a) (s+r)) (delay v)) (r+22+905*(v.length+1)+11)
      0 (speedBit v a) := by
  have z : Safe a.toNat (finish v) :=
    (safe_append _ _ _).mpr ⟨h,trivial,trivial⟩
  have g := through s z (pin Race.tail) r
  have u := Machine.Restart.release g.1 g.2.1 g.2.2
  rw [show (finish v).length=v.length+1 by simp [finish],
    show value a.toNat (finish v)=Op.raiseOdd.eval (result v a) by
      rw [finish,value_append];rfl,detects] at u
  exact ⟨by omega,u⟩

theorem delivers (s : Nat) (h : Safe a.toNat v) :
    Cap.Line (board s v a) s (length v) (delay v) 11
      (gain false (speedBit v a)*buffer v) (speedBit v a) := by
  have d (r : Nat) : drop (snapshot (board s v a) (s+r)) (r+length v)=idle 11 := by
    have g := Machine.Restart.Sync.recover (sends s h r).2.2
    rw [length,buffer,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc,g,
      Lock.phase,Lock.bits,show delay v%15=4 by unfold delay;omega]
    rfl
  refine ⟨⟨?_,11,d⟩,d⟩
  intro r
  have t := (sends s h r).later (buffer v)
  rw [pulseAt,Nat.zero_add] at t
  rw [length,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
  exact t

theorem alarm (h : Safe a.toNat v) (l : 19≤e) :
    Pulse (input v a e) ↔ result v a=0 := by
  have g := delivers (offset v e) h
  constructor
  · intro t
    by_cases q : result v a=0
    · exact q
    exact False.elim ((layout v e).silent g (Or.inr (by simp [speedBit,bit,q])) t)
  intro t
  rw [show speedBit v a=false by simp [speedBit,bit,t]] at g
  exact (layout v e).early g (by simp only [gain,if_true,threshold];omega)

theorem pinSite (v : List Op) (a : Bool) (e : Nat) : input v a e (↑(offset v e)-2)=a := by
  rw [input,Cap.close,if_neg (by omega),board,origin]

theorem same (v : List Op) (a b : Bool) (e : Nat) (i : Int) (h : i≠↑(offset v e)-2) :
    input v a e i=input v b e i := by simp [input,Cap.close,board,shared _ _ a b i h]

theorem west (v : List Op) (a : Bool) (e : Nat) :
    HiddenTile.Restart.Past (input v a e) (-927-4*↑(begin v e)) := Cap.past _ _ _

theorem east (v : List Op) (a : Bool) (e : Nat) (i : Int) (h : ↑(offset v e)-2<i) :
    input v a e i=false := by
  rw [input,Cap.close,if_neg (by omega),board,install,if_neg (by omega),if_neg (by omega)]

end Rule30.Grid.Revisit.ClockRail.Parity.Check
