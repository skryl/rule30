import Rule30.TwoFiveStation

/-!
A single raw bit controls each literal in a disjunction of conjunctions.
States 0,4,3 represent won, still possible and failed. The last literal
also latches success and arms the next conjunction. Each symbol takes
26 ticks, including rearming. No symbol consults the previous state
during its preparation.
-/
namespace Rule30.Two.Feedback.Five.Latch
open Recurrent Control Packet Routing Routing.Op

structure Test where
  last : Bool
  bit : Bool
  deriving Repr, DecidableEq

def Test.base (a : Test) := if a.last then 61660 else 26602
def Test.code (a : Test) := a.base+262144*a.bit.toNat
def Test.codes (a : Test) := [a.code,140453]
def Test.index (a : Test) := 2*a.last.toNat+a.bit.toNat
def Test.action (a : Test) (s : State) : State :=
  [[0,0,3,3,3],[0,0,3,3,4],[0,0,4,4,4],[0,0,0,4,0]][a.index]![s.val]!
def Test.change (a : Test) : Test := ⟨a.last,!a.bit⟩

private def plans (a : Test) (s : State) : Dense.Steps := [
  [(8,"33133"),(8,"33313")],
  [(9,"13333"),(8,"13333")],
  [(7,"13333"),(8,"13333")],
  [(8,"1313131"),(8,"13333")],
  [(9,"31333"),(11,"13333")],
  [(9,"13333"),(8,"13333")],
  [(8,"13333"),(8,"33313")],
  [(9,"13333"),(8,"31333")],
  [(11,"13333"),(11,"13333")],
  [(11,"31333"),(12,"13333")],
  [(9,"33133"),(8,"13333")],
  [(9,"13333"),(8,"13333")],
  [(9,"1133311"),(9,"31333")],
  [(7,"13333"),(9,"31333")],
  [(11,"31333"),(9,"13333")],
  [(11,"13333"),(12,"33133")],
  [(9,"13333"),(8,"13333")],
  [(10,"13333"),(8,"13333")],
  [(9,"13333"),(10,"13333")],
  [(9,"31333"),(8,"13333")]][5*a.index+s.val]!

theorem Test.safe (a : Test) : a.codes.all Dense.safe=true := by
  rcases a with ⟨c,b⟩
  decide +revert +kernel

set_option maxHeartbeats 3000000 in
private theorem checked (a : Test) (s : State) :
    Five.check (a.action s) a.codes (plans a s) 8 (packet s)=true := by
  rcases a with ⟨c,b⟩
  decide +revert +kernel

def Test.gate (a : Test) : Device where
  tape := a.codes
  action := a.action
  safe := a.safe
  run := fun {_ _ s} h => run_all (qs:=a.codes) (ps:=plans a s)
    (s:=a.action s) a.safe h.base h.data (checked a s)

def level (won valid : Bool) : State := if won then 0 else if valid then 4 else 3

theorem gate (c b w v : Bool) :
    (Test.mk c b).gate.action (level w v)=
      if c then level (w || (v && b)) true else level w (v && b) := by
  decide +revert +kernel

theorem raw (w v : Bool) :
    (packet (level w v)).testBit 2=w ∧ (packet (level w v)).testBit 7=(!w && v) := by
  decide +revert +kernel

private def short (a : Test) : Op := ⟨13,18,a.base,10⟩

private theorem protect (a : Test) : (short a).Safe := by
  rcases a with ⟨c,b⟩
  constructor <;> decide +revert +kernel

private theorem valid (a : Test) : (Dense.cmd a.code).Safe := by
  have h := a.safe
  rw [Test.codes,List.all_cons,Bool.and_eq_true] at h
  exact Dense.shielded h.1

private def front (r : Row) : Row := fun i => r (i-1)

private theorem shifted (r : Row) (a : Test) (j : Int) :
    (short a).turn (front r) j=(Dense.cmd a.code).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

theorem wire {a : Test} {x y : Row} (h : LeftEq x (Dense.load a.codes y)) :
    x (-1)=a.bit ∧ LeftEq (toggle x (-1)) (Dense.load a.change.codes y) := by
  let t := Dense.load [140453] y
  have h' : LeftEq x ((Dense.cmd a.code).load t) := h
  obtain ⟨p,k⟩ := readied (valid a) h'
  have data : Has x (-19) 19 a.code := p
  rcases a with ⟨c,b⟩
  let a := Test.mk c b
  refine ⟨(data 18 (by decide)).symm.trans (by cases c <;> cases b <;> rfl),?_⟩
  have f : (short a).Present (front x) := by
    intro i hi
    change i<18 at hi
    change a.base.testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace data (m:=18) (b:=a.base) (by decide)
      (by unfold a;cases c <;> cases b <;> decide) i hi)
  have e : LeftEq (front x) (front (toggle x (-1))) := by
    intro i hi
    rw [front,front,toggle,if_neg (by omega)]
  have z : (Dense.cmd a.change.code).Present (toggle x (-1)) := by
    have m := changed data 18
    rw [show (-19 : Int)+↑(18:Nat)= -1 by decide,
      show (Test.mk c b).code ^^^ (1 <<< 18)=a.change.code by
        unfold a;cases c <;> cases b <;> decide] at m
    exact m
  have r := ready (valid a.change) t
  intro i hi
  apply recover (valid a.change) (n:=(-i).toNat) z r.1 _ i (by omega) hi
  intro j _ hj
  have v := shield (protect a) f e j hj
  rw [shifted x,show short a=short a.change by rfl,shifted _ a.change,k j hj] at v
  exact v.symm.trans (r.2 j hj).symm

end Rule30.Two.Feedback.Five.Latch
