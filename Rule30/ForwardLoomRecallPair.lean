import Rule30.ForwardLoomRecallCompare

/-! Two equally long inputs. Only one raw bit may change,
with arbitrarily many earlier and later vacant groups. -/
namespace Rule30.ForwardLoom.Recall
open Seam

def earlierBits (a : Nat) := [false]++zeros a
def data (a d : Nat) (b : Bool) := earlierBits a++b::false::zeros d
def groups (a d : Nat) := 2*(a+d)+3
def send (a : Nat) := 40*a+24
def emit (a : Nat) := 40*a+40
def enter (a d : Nat) := 4*groups a d+4*a+2
def target (a d : Nat) (b : Bool) := beginAt (data a d b)

theorem reached (a : Nat) : Prefix (earlierBits a) true 0 :=
  (entered 0).waiting a

theorem full (a d : Nat) (b : Bool) : Prefix (data a d b) (!b) b.toNat := by
  have e := (reached a).snoc (b:=b) (by cases b <;> rfl)
  have m := (e.snoc (b:=false) rfl).waiting d
  rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append] at m
  cases b <;> exact m

theorem counts (a d : Nat) (b : Bool) : (data a d b).length=groups a d := by
  simp [data,groups,earlierBits,zeros];omega

theorem timing (a : Nat) : (earlierBits a).length=2*a+1 := by
  simp [earlierBits,zeros]

theorem exactTime (a d : Nat) :
    CTS.halted (after (target a d false) (6*groups a d)) ∧
    (∀t<6*groups a d,¬CTS.halted (after (target a d false) t)) ∧
    (∀j,issued (after (target a d true) (6*groups a d+2+(4*j+3)))=loop) := by
  have z := exhausted (full a d false)
  rw [counts] at z
  refine ⟨z.1,z.2,fun j => ?_⟩
  have k := live (n:=0) (full a d true) j
  rw [entryTime,counts,show 4*groups a d+2*(groups a d+(0+1))=6*groups a d+2 by omega] at k
  exact k

theorem tag (a d : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (target a d b) ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(exactTime a d).1⟩⟩
  exact ⟨fun e => False.elim (survives (n:=0) (full a d true) e),by simp⟩

end Rule30.ForwardLoom.Recall
