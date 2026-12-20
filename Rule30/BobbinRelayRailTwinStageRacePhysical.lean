import Rule30.BobbinRelayRailTwinStageRaceRead
import Rule30.BobbinRelayRailTwinStageRenewStock

/-!
A common line in space-time separates two possible outcomes. The
same tick-one AND contact selects perpetual highs or a first low
after twice the unary input. The monitor and its clock are fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def supply (k : Nat) := Renew.adapter .flip (stock k)
def initial (p q : Bool) (k : Nat) :=
  Rec.concat (Renew.header p q).testBit 3 (Repeat.unscan [hot] (supply k))
def clock (j : Nat) := 5+1995*j
def site (j : Nat) : Int := -16-857*↑j

theorem pins (p q : Bool) (k : Nat) :
    initial p q k 0=(!p) ∧ initial p q k 1=(!q) ∧
    drop (initial p q k) 2=drop (initial true true k) 2 := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> rfl
  · cases p <;> cases q <;> rfl
  funext i
  cases i with
  | zero => cases p <;> cases q <;> rfl
  | succ i => rw [drop,drop,initial,initial,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]

theorem entry (p q : Bool) (k : Nat) :
    steps (initial p q k) 1 2=(p && q) ∧ drop (steps (initial p q k) 1) 3=supply k := by
  have h : trace (steps (initial p q k) 1) 3 1=[hot] := by
    rw [show (3:Nat)=1+2 by decide,trace]
    change [state (push (initial p q k)) (1+2)]=_
    rw [Growth.decode]
    cases p <;> cases q <;> rfl
  refine ⟨by cases p <;> cases q <;> rfl,?_⟩
  rw [Repeat.before,h,initial,Rec.tail,Repeat.packed]

theorem contact (p q : Bool) (k : Nat) : Rule30.run (row (initial p q k)) 1 (-1)=(p && q) := by
  have h := (entry p q k).1
  rw [←run_eq] at h
  exact h

theorem launch {x : Tape} {k : Nat} (h : drop x 3=supply k) :
    Primed (steps x 4) 22 pulse 0 (Turn.lead (!x 2)) ∧ drop (steps x 4) 22=stock k :=
  Renew.release (n:=2) (by decide) h

theorem live {x : Tape} {k j : Nat} (h : drop x 3=supply k) (p : 0<j)
    (l : x 2=false ∨ j≤2*k) :
    steps x (4+1995*j) (21+2852*j)=(!x 2 || decide (j<2*k)) := by
  obtain ⟨a,d⟩ := launch h
  have e : (!x 2)=true ∨ j≤0+2*k := by simpa using l
  have z := probe (n:=21) (i:=0) (by decide) a d p e
  rw [Nat.zero_add] at z
  rw [steps_add]
  exact z

theorem signal (p q : Bool) (k j : Nat) (pos : 0<j) (l : (p && q)=false ∨ j≤2*k) :
    Rule30.run (row (initial p q k)) (clock j) (site j)=(!(p && q) || decide (j<2*k)) := by
  obtain ⟨a,d⟩ := entry p q k
  have z := live d pos (by rw [a];exact l)
  rw [a,←steps_add,show 1+(4+1995*j)=clock j by unfold clock;omega,←run_eq] at z
  rw [show site j=↑(clock j)-↑(21+2852*j) by unfold clock site;omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using z

theorem diagnostic (p q v : Bool) (k j : Nat) (pos : 0<j) (l : v=false ∨ j≤2*k) :
    Rule30.run (Rec.trial (row (initial p q k)) 1 (-1) v)
      (4+1995*j) (site j)=(!v || decide (j<2*k)) := by
  let y := replace (steps (initial p q k) 1) 2 v
  have d : drop y 3=supply k := by
    funext i
    unfold y
    rw [drop,replace,if_neg (by omega)]
    exact congrFun (entry p q k).2 i
  have b : y 2=v := if_pos rfl
  have z := live d pos (by rw [b];exact l)
  rw [b] at z
  have u := Rec.placed (initial p q k) 2 1 v (clock j) (21+2852*j) (by unfold clock;omega)
  rw [show clock j-1=4+1995*j by unfold clock;omega,
    show ↑(clock j)-↑(21+2852*j)=site j by unfold clock site;omega,
    Rec.edited,run_eq _ 1,run_eq] at u
  exact u.symm.trans z

theorem firstLow (p q : Bool) (k : Nat) (hk : 0<k) :
    (∀j,0<j → j<2*k → Rule30.run (row (initial p q k)) (clock j) (site j)=true) ∧
    Rule30.run (row (initial p q k)) (clock (2*k)) (site (2*k))=(!(p && q)) ∧
    ((∀j,0<j → Rule30.run (row (initial p q k)) (clock j) (site j)=true) ↔
      (p && q)=false) := by
  have miss := signal p q k (2*k) (by omega) (Or.inr (by omega))
  simp only [Nat.lt_irrefl,decide_false,Bool.or_false] at miss
  refine ⟨fun j u z => ?_,miss,fun h => ?_,fun h j u => ?_⟩
  · rw [signal _ _ _ _ u (Or.inr (by omega)),decide_eq_true z,Bool.or_true]
  · have e := miss.symm.trans (h _ (by omega))
    cases v : (p && q)
    · rfl
    rw [v] at e;contradiction
  rw [signal _ _ _ _ u (Or.inl h),h];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
