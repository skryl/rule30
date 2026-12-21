import Rule30.BobbinLogicReturnCyclerTwinAligned

/-! Every successful Check on an operation with positive scale
forces the exact front alignment. On a push, the outgoing phase
must even agree after the extra sweep, and the outputs can differ
only by trailing zeros. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
set_option Elab.async false

def endpoint (c : Control) := (send 4 c.front).write

variable {left : Bool} {o : Op} {r : Digit} {c v w : Control}

theorem point (g : Paths left o r c) : endpoint c=4 := by
  have h := g.1
  rw [startMarker,startEnter,act] at h
  exact (List.cons.inj h).1

theorem evaluate {active : Bool} {u v : Control} {m n : Nat}
    (t : send 0 (plan active u m n)=send 0 (plan active v m n)) :
    (send 4 (plan active u m n)).ones=(send 4 (plan active v m n)).ones := by
  change Branch.sec _ 4=Branch.sec _ 4
  rw [Normal.uniform,Normal.uniform (plan active v m n)]
  exact congrArg (fun s : State => Normal.move 4 s.ones) t

theorem frontCut {a : Nat} {u v : Control} (h : ∀ x y, Matches left a u v x y)
    (z : 0<a) : Aligned left (endpoint u) (profile u) (endpoint v) (profile v) := by
  let n := (profile u).length+(profile v).length+1
  have l : (profile u).length+(profile v).length<n := Nat.lt_succ_self _
  have g := evaluate (h n n)
  unfold plan at g
  cases left
  · have j : (profile u).length+(profile v).length<a*n :=
      Nat.lt_of_lt_of_le l (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n z)
    simp only [layout,Bool.false_eq_true,if_false,List.append_assoc] at g
    rw [send.append 4 u.front,send.append 4 v.front] at g
    exact align (active:=false) (n:=a*n) (u:=u.mid++(Five.store n++u.last))
      (v:=v.mid++(Five.store n++v.last)) g j
  · simp only [layout,if_true,List.append_assoc] at g
    rw [send.append 4 u.front,send.append 4 v.front] at g
    exact align (active:=true) (n:=n) (u:=u.mid++(Reel.ticks 2 (a*n)++u.last))
      (v:=v.mid++(Reel.ticks 2 (a*n)++v.last)) g l

theorem checked (h : Check left o r c v) (z : 0<o.scale) :
    Aligned (!left) (endpoint (residual left o r c)) (profile (residual left o r c))
      (endpoint v) (profile v) :=
  frontCut (u:=residual left o r c) (v:=adjusted left o v) ((corners (!left) o.scale _ _).mp h.2) z

theorem sendAgain (g : Paths left o r c) :
    act (profile c) ((marker r o).tail++[4])=
      (enter left r o).tail++[endpoint (residual left o r c)] ∧
    below (profile c) ((marker r o).tail++[4])=profile (residual left o r c) := by
  have b : marker r o=4::(marker r o).tail := by rw [startMarker];rfl
  have i : enter left r o=4::(enter left r o).tail := by rw [startEnter];rfl
  have t := g.1
  rw [b,i,act] at t
  rw [Action.extend,Action.below.append,profile,(List.cons.inj t).2]
  unfold endpoint residual profile
  rw [b,below]
  exact ⟨rfl,rfl⟩

theorem pushCut (h : Check true o r c v) (z : 0<o.scale) (k : endpoint v=4) :
    act (profile c) ((marker r o).tail++[4])=(enter true r o).tail++[4] ∧
    ∃ i j, below (profile c) ((marker r o).tail++[4])++Reel.ticks 0 i=
      profile v++Reel.ticks 0 j := by
  obtain ⟨a,b⟩ := sendAgain h.1
  obtain ⟨e,j⟩ := quiet (checked h z)
  rw [a,b,e,k]
  rw [e,k] at j
  exact ⟨rfl,j⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
