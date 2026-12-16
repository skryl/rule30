import Rule30.DoubleTapePentRadixPairCycle
import Rule30.DoubleTapePentRadixSevenRestart

/-! One-cell experiments on the ordinary quiet orbit. The same
alarm schedules result from changing an incoming data bit or
changing the corresponding generated write. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
open Seven (splice Seen)

def editA (x : Row) (k : Nat) (a : Bool) :=
  splice x (writeA (orbit x (4*k)) a) (4*k) 65778
def editB (x : Row) (k : Nat) (b : Bool) :=
  splice x (writeB (orbit x (4*k)) b) (4*k) 68430
def operandA (x : Row) (k : Nat) (u : Bool) :=
  splice x (dataA (orbit x (4*k)) u) (4*k) 64493
def operandB (x : Row) (k : Nat) (v : Bool) :=
  splice x (dataB (orbit x (4*k)) v) (4*k) 67145

def Schedule (f : Nat → Row) (k : Nat) (a b : Bool) := ∀t,
  (Seen f t ↔ ∃r,t=anchor (4*k+1+r) ∧ due a b r) ∧
  (detector.fires (f t) ↔ ∃r,t=anchor (4*k+1+r) ∧ due a b r)

variable {x z : Row} {k t d : Nat} {a b : Bool}

theorem schedule (g : Station.Restart x z (4*k) t d (stream data) 6 (bits false a b)) :
    Schedule (splice x z (4*k) t) k a b := by
  intro j
  rw [g.vertical,g.spatial]
  have e : ∀r,state (Station.maps (stream data)) (4*k+1) (bits false a b) r=4 ↔ due a b r :=
    fun r => reportsAt k r a b
  simp only [e,and_self]

theorem Live.restart (g : Live x) (k : Nat) (a : Bool) :
    Station.Restart x (writeA (orbit x (4*k)) a) (4*k) 65778 3759
      (stream data) 6 (bits false a true) := by
  have h := ((g.ready k).writeA a).2.2
  rw [show data (4*k)=data 0 from same k 0] at h
  exact ⟨g,fun t => (g.quiet t).1,h,by decide,by decide⟩

theorem Live.firstWrite (g : Live x) (k : Nat) (a : Bool) :
    Schedule (editA x k a) k a true := schedule (g.restart k a)

theorem Live.secondWrite (g : Live x) (k : Nat) (b : Bool) :
    Schedule (editB x k b) k true b := by
  have h := (g.ready k).writeB b
  rw [show data (4*k)=data 0 from same k 0] at h
  exact schedule (x:=x) (z:=writeB (orbit x (4*k)) b) (t:=68430) (d:=1107)
    ⟨g,fun t => (g.quiet t).1,h,by decide,by decide⟩

theorem Live.firstOperand (g : Live x) (k : Nat) (u : Bool) :
    Schedule (operandA x k u) k (!u) true := by
  have h := ((g.ready k).dataA u).2.2.2
  rw [show data (4*k)=data 0 from same k 0,show left 6 u=(!u) by cases u <;> decide] at h
  exact schedule (x:=x) (z:=dataA (orbit x (4*k)) u) (t:=64493) (d:=5044)
    ⟨g,fun t => (g.quiet t).1,h,by decide,by decide⟩

theorem Live.secondOperand (g : Live x) (k : Nat) (v : Bool) :
    Schedule (operandB x k v) k true v := by
  have h := ((g.ready k).dataB v).2
  rw [show data (4*k)=data 0 from same k 0,show right 6 v=v by cases v <;> decide] at h
  exact schedule (x:=x) (z:=dataB (orbit x (4*k)) v) (t:=67145) (d:=2392)
    ⟨g,fun t => (g.quiet t).1,h,by decide,by decide⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
