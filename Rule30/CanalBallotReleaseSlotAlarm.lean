import Rule30.CanalBallotReleaseSlotRead

/-! The retained symbol alone decides the stationary alarm on
all six words with a generated zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
open Pending (Seed)
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {p q c : Bool} {m : Nat}

theorem detect (h : Seed x (post m) p q true) (a : 0<m) (g : Pending.bit p q=true) :
    Cycle.Miss (path x (post m)) (1677*m+8) := by
  obtain ⟨w,y⟩ := deliver h g (13*m-2)
  let j := 129*m-1
  rw [show post m-82-41*↑(13*m-2:Nat)=0 by unfold post;omega,
    show 258+129*(13*m-2)=Cycle.date j+5 by unfold j Cycle.date;omega] at w y
  have f : Lower x 0 11 := h.clock (t:=0) (u:=false) (v:=false) a (by omega)
  have z := Cycle.fromZero (j:=j) (y:=path x (post m))
    (fun i l => clock _ _ f (by unfold post;omega) (t:=i) (fun k b => w.2 k (by omega)) 3)
    ⟨y.1,y.now.2⟩ (later _ _ (by unfold j Cycle.date;omega))
  rw [show 1677*m+8=Cycle.date j+13 by unfold j Cycle.date;omega]
  exact z.2.2.2

theorem silent (h : Seed x (post m) p q false) (a : 0<m)
    (g : Pending.bit p q=true) (t : Nat) :
    ¬Cycle.alarm (path x (post m)) t := by
  have z := deny h g (13*m-1)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z
  have f : Lower x 0 11 := h.clock (t:=0) (u:=false) (v:=false) a (by omega)
  exact Cycle.dormant (fun i _ => clock _ _ f (by unfold post;omega) (t:=i) (fun k _ => z k) 3)

theorem alarm (h : Seed x (post m) p q c) (a : 0<m) (g : Pending.bit p q=true) :
    ((∃t,Cycle.alarm (path x (post m)) t) ↔ c=true) ∧
    (c=true → Cycle.Miss (path x (post m)) (1677*m+8)) := by
  cases c
  · exact ⟨iff_of_false (fun ⟨t,f⟩ => silent h a g t f) (by decide),by simp⟩
  have z := detect h a g
  exact ⟨iff_of_true ⟨_,z.2.2.2.1⟩ rfl,fun _ => z⟩

theorem toggle (h : Seed x (post m) p q c) (a : 0<m) (g : Pending.bit p q=true) :
    let y := Repair.intervene x 56 (post m-11)
    ((∃t,Cycle.alarm y t) ↔ ¬∃t,Cycle.alarm (run x) t) ∧
    ((∃t,Cycle.alarm y t) ↔ halt p q (!c)) ∧
    (∀k,k≤20 ∨ c=false → read y (post m) k=(current p q (if k<19 then c else !c) k).tape) := by
  have e := (alarm h a g).1
  have f := (machine h a).2.1
  refine ⟨e.trans ?_,e.trans ?_,fun k d => display h g k d⟩
  · rw [f,outcome]
    unfold Pending.bit at g
    rw [Bool.not_eq_true'] at g
    rw [g]
    cases c <;> decide
  rw [outcome]
  unfold Pending.bit at g
  rw [Bool.not_eq_true'] at g
  rw [g]
  cases c <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
