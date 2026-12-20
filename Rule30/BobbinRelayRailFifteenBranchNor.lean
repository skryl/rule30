import Rule30.BobbinRelayRailFifteenBranchReceiver
import Rule30.BobbinRelayRailCountEdit

/-!
Destructive NOR in the same format that supports unbounded addition.
The instruction is 151 rays. Only ray zero in the instruction varies.
After four inverse scans the entire chosen continuation is restored.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

structure Loaded (x : Tape) (n i : Nat) (s : Tape) : Prop where
  value : Has x n i
  tail : drop x n=s

def endStock (s : Tape) := Rec.concat receiver.testBit 102 (fillTrace lead s)

def switchWord (b : Bool) := if b then 0xc737c636dddd else 0xc737c636dddc
def norStock (b : Bool) (s : Tape) := Rec.concat (switchWord b).testBit 49 (endStock s)
def nor (i : Nat) (b : Bool) := !((i != 0) || b)

def raisePath : Plan := [
  (1,[cold,hot,cold,hot,warm,hot]),
  (4,[cold,hot,cold,cold,hot,warm,hot]),
  (6,[hot,warm,hot,cold,cold,hot,warm,hot]),
  (5,[warm,hot,warm,hot,warm,cold,hot,warm,hot]),
  (5,[hot,warm,hot,cold,cold,hot,cold,hot,warm,hot]),
  (5,[warm,hot,cold,hot,cold,cold,hot,cold,hot,warm,hot]),
  (5,[hot,warm,hot,cold,hot,cold,cold,hot,cold,hot,warm,hot]),
  (5,[hot,warm,hot,warm,hot,hot,warm,hot,warm,cold,hot,warm,hot]),
  (7,[cold,hot,cold,hot,cold,cold,hot,warm,hot,hot,warm,hot,warm,hot]),
  (4,[hot,warm,cold,hot,cold,hot,hot,hot,warm,hot,cold,cold,hot,warm]),
  (2,[hot,warm,hot,cold,cold,hot,cold,hot,hot,warm,hot,warm,hot,warm])]

theorem raise_ok : verify target raisePath (switchWord false) marker=true := by
  decide +kernel

theorem reject (b : Bool) : walk [hot] (switchWord b).testBit 49=[cold] := by
  cases b <;> decide +kernel

theorem inhibit : walk [cold] (switchWord true).testBit 49=[cold] := by decide +kernel

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem finish (h : At x n (code b)) (e : drop x n=endStock s) :
    Loaded (passes x 4) (n+102) b.toNat s := by
  have r : Window x n 102 receiver.testBit := fun k hk => (congrFun e k).trans (if_pos hk)
  obtain ⟨a,c⟩ := At.take (receive h r)
  exact ⟨c,restore lead a (by rw [Rec.split,e,endStock,Rec.tail])⟩

theorem select (h : Has x n i) (w : Window x n 49 (switchWord b).testBit) :
    At x (n+49) (code (nor i b)) := by
  cases i with
  | zero =>
    cases b
    · exact proven (s:=raisePath) (w:=switchWord false) h w raise_ok
    have a := (At.take (a:=[cold]) (b:=[hot,warm,hot,hot]) h).1
    exact (w.sweep a).trans inhibit
  | succ i =>
    have a := (At.take (a:=[hot]) (b:=pulse15.tail) h.cons.1).1
    rw [show nor (i+1) b=false by simp [nor]]
    exact (w.sweep a).trans (reject b)

theorem execute (h : Loaded x n i (norStock b s)) :
    Loaded (passes x 4) (n+151) (nor i b).toNat s := by
  have w : Window x n 49 (switchWord b).testBit :=
    fun k hk => (congrFun h.tail k).trans (if_pos hk)
  exact finish (select h.value w) (by rw [Rec.split,h.tail,norStock,Rec.tail])

theorem literal (s : Tape) (b : Bool) : norStock b s 0=b := by cases b <;> rfl

theorem wire (e : drop x n=norStock b s) (v : Bool) :
    drop (replace x n v) n=norStock v s := by
  have d (b v : Bool) (j : Fin 49) : 0<j.val →
      (switchWord b).testBit j.val=(switchWord v).testBit j.val := by decide +revert +kernel
  funext j
  rw [drop,replace,show x (n+j)=_ from congrFun e j]
  by_cases z : j=0
  · subst j;rw [if_pos (Nat.add_zero n),literal]
  rw [if_neg (by omega),norStock,norStock,Rec.concat,Rec.concat]
  split
  · exact d b v ⟨j,by assumption⟩ (show 0<j by omega)
  rfl

theorem override (h : Loaded x n i (norStock b s)) (v : Bool) :
    Loaded (passes (replace x n v) 4) (n+151) (nor i v).toNat s :=
  execute ⟨(unchanged x n v _).trans h.value,wire h.tail v⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
