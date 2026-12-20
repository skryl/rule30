import Rule30.BobbinRelayRailTwinStageRaceGuardRun

/-!
The first generated cell is the zero test. It is copied twice on the
following tick. Those copies feed an XOR with the instruction bit.
The rest of the first-tick suffix is independent of the count and marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def front (a z : Bool) := if z then Turn.lead a else pulse.reverse
def first (z : Bool) := if z then cold else hot
def suffix (b : Bool) (s : Tape) := drop (fill cold (load b s)) 1
def result (z b : Bool) := z ^^ b

variable {x y s : Tape} {n i : Nat} {a b : Bool}

theorem source (h : Primed x n pulse (15*i) (Turn.lead a)) :
    Future x n (front a (i==0)) := by
  cases i with
  | zero => exact h.mark
  | succ i =>
    have e := Renew.prefixTrain (r:=1) (AndWave.exactFront h) (by omega)
    rw [front,show (i+1==0)=false by simp,if_neg (by decide),Future,
      List.length_reverse,List.reverse_reverse]
    exact e

theorem pair (h : Primed x n pulse (15*i) (Turn.lead a)) :
    state (push x) n=first (i==0) ∧ state (push (push x)) n=warm := by
  have f := source h
  generalize (i==0)=z at *
  have l (a z : Bool) : front a z=first z :: warm :: (front a z).drop 2 := by
    cases a <;> cases z <;> rfl
  rw [l,future_cons,future_cons] at f
  exact ⟨f.1,f.2.1⟩

theorem contact (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) :
    steps x 1 n=(i==0) ∧ drop (steps x 1) (n+1)=suffix b s := by
  have t := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at t
  rw [(pair h).1,d] at t
  constructor
  · have e := congrFun t 0
    refine e.trans ?_
    cases b <;> cases (i==0) <;> rfl
  change drop (push x) (n+1)=_
  rw [Rec.split,t,suffix]
  funext j
  rw [drop,drop,Nat.add_comm 1 j]
  cases j with
  | zero => cases b <;> cases (i==0) <;> rfl
  | succ j => rfl

theorem copies (hn : 2≤n) (q : state (push y) n=warm)
    (d : drop y (n+1)=suffix b s) :
    steps y 1 (n+1)=y n ∧ steps y 1 (n+2)=y n ∧
    steps y 1 (n+3)=b ∧ steps y 2 (n+3)=result (y n) b := by
  have e : y (n-1)=false := by
    have t : (state (push y) (n-1+1)).bit=y (n-1) := congrFun (RingScan.recover y) _
    rw [Nat.sub_add_cancel (by omega),q] at t
    exact t.symm
  have cells : y (n+1)=false ∧ y (n+2)=false ∧ y (n+3)=b := by
    refine ⟨(congrFun d 0).trans ?_,(congrFun d 1).trans ?_,(congrFun d 2).trans ?_⟩ <;>
      cases b <;> rfl
  have f : push y (n+1)=y n := by
    rw [show n+1=n-1+2 by omega,push,Nat.sub_add_cancel (by omega),
      show n-1+2=n+1 by omega,cells.1,e]
    simp
  have g : push y (n+2)=y n := by rw [push,cells.2.1,cells.1];simp
  have v : push y (n+3)=b := by
    rw [show n+3=n+1+2 by omega,push]
    simp only [cells.1,cells.2.1,cells.2.2,Bool.false_or,Bool.xor_false]
  refine ⟨f,g,v,?_⟩
  change push (push y) (n+1+2)=_
  rw [push,v,g,f,Bool.or_self,result,Bool.xor_comm]

theorem actual (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) :
    steps x 1 n=(i==0) ∧ steps x 2 (n+1)=(i==0) ∧ steps x 2 (n+2)=(i==0) ∧
    steps x 2 (n+3)=b ∧ steps x 3 (n+3)=result (i==0) b := by
  obtain ⟨e,t⟩ := contact h d
  have z := copies hn (pair h).2 t
  change push x n=(i==0) at e
  rw [e] at z
  exact ⟨e,z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
