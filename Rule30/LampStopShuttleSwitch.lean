import Rule30.LampStopShuttleRelayResult

/-!
The single-cell switch in the last cursor also works at internal
registers. Its two approaches expose identical boundary data to the
west at every tick of the remaining flight. Every unread packet is
therefore preserved exactly when the alternate register is delivered.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
set_option Elab.async false
set_option maxHeartbeats 2200000

def view (x : Row) (z : Int) : Row := fun i => x (z+i)
def flip (x : Row) (z : Int) : Row := fun i => if i=z then !x i else x i

variable {x y : Row} {z j : Int} {s t n a : Nat} {p : Bool}

theorem viewRun (x : Row) (z : Int) (t : Nat) :
    run (view x z) t=view (run x t) z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [view,step,show z+(i-1)=z+i-1 by omega,Int.add_assoc]

theorem viewHas (z j : Int) (h : Has x (z+j) n a) : Has (view x z) j n a := by
  intro i l
  rw [view,←Int.add_assoc,h i l]

theorem unview (h : Has (view x z) j n a) : Has x (z+j) n a := by
  intro i l
  rw [h i l,view,Int.add_assoc]

theorem covered (h : ∀i<j,y i=x i) (q : Edge y j s) (g : Edge x j s) :
    ∀i<j+1,step y i=step x i := by
  intro i l
  by_cases e : i=j
  · subst i
    rw [step,step,h _ (by omega),localRule,localRule,q.2,g.2]
  have r : y (i+1)=x (i+1) := by
    by_cases v : i+1=j
    · rw [v,q.1,g.1]
    exact h _ (by omega)
  rw [step,step,h (i-1) (by omega),h i (by omega),r]

private theorem intact (h : Has x (-215) 343 (Sail.entire p)) (t : Nat) (l : t≤214) :
    ∀ i : Int, i< -213+↑t → run (Sail.flip (run x 2)) t i=run (run x 2) t i := by
  induction t with
  | zero =>
    intro i v
    exact if_neg (by omega)
  | succ t ih =>
    have k : Has x (-215) 342 (trit.prepend 0 (trit.state (stateBit p))) :=
      h.replace (by decide) (by cases p <;> decide +kernel)
    have a := (remainder (Sail.replace h) (Sail.approachOK p) (r:=t) (by omega)).1
    have b := (last_packet k (r:=2+t) (by omega)).1
    rw [show 216-(2+t)=214-t by omega,run_add] at b
    rw [show 1-↑(214-t:Nat)= -213+↑t by omega] at a b
    rw [show -213+↑(t+1:Nat)= -213+↑t+1 by omega]
    exact covered (ih (by omega)) a b

theorem release (h : Has x (j-216) 343 (Sail.entire p)) :
    let y := flip (run x 2) (j+116)
    run x 2 (j+116)=(!p) ∧
    (∀ t : Nat,t≤214 → ∀ i<j-214+↑t,run y t i=run (run x 2) t i) ∧
    Has (run y 214) j 16 (trit.state (stateBit p)) := by
  have s : Has (view x (j-1)) (-215) 343 (Sail.entire p) :=
    viewHas _ _ (by rw [show j-1+ -215=j-216 by omega];exact h)
  have change : Sail.flip (run (view x (j-1)) 2)=view (flip (run x 2) (j+116)) (j-1) := by
    rw [viewRun]
    funext i
    simp only [Sail.flip,view,flip,show j-1+i=j+116 ↔ i=117 by omega]
  have d := Sail.reversing (Sail.replace s)
  rw [change,viewRun] at d
  have a := unview d
  rw [show j-1+1=j by omega] at a
  have u := Sail.cursorBit s
  rw [viewRun,view,show j-1+117=j+116 by omega] at u
  refine ⟨u,?_,a⟩
  intro t l i e
  have w := intact s t l (i-(j-1)) (by omega)
  rw [change,viewRun,viewRun x _ 2,viewRun (run x 2),view,view,
    show j-1+(i-(j-1))=i by omega] at w
  exact w

end Rule30.LampStop.Shuttle.Switch
