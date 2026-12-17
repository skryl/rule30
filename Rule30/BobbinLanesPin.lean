import Rule30.BobbinLanesDate

/-!
The operation itself has a physical one-cell representation on
every turn. Read the complement at site 2446 at offset 64233.
The immediately eastern site is high for both operations.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000
open Routing.Op (readied LeftEq)
open Rule30.Packet (Has)
open Recurrent (frame frame_add)

def remaining (op : Op) (x : Row) := carry (if op then 0 else 8) (Ring.circuit x)
def bit (x : Row) (k : Nat) := run x (period*k+64233) 2446

variable {x y : Row} {i : Value} {op : Op} {p : Program} {n : Nat}

theorem stage (b : Op) (x : Row) : Ring.setup b x=carry 17 (remaining b x) := by
  rw [Ring.setup,Ring.finish,remaining,←carry_add,←carry_add]
  cases b <;> rfl

private theorem begins {q : Nat} {qs : List Nat} (a : guard q=true)
    (h : LeftEq x (batch (q::qs) y)) : Has x (-19) 19 q :=
  (readied (shielded a) (y:=batch qs y) h).1

theorem command (h : LeftEq x (remaining op y)) :
    Has x (-19) 19 (if op then 327498 else 431285) := by
  cases op
  · have a : guard 431285=true := by have z := advanceSafe;simpa [advance] using z
    rw [remaining,if_neg (by decide),carry,List.replicate_succ] at h
    exact begins a h
  have a : guard 327498=true := by
    have h := Ring.safe.1
    simp only [Ring.lead,List.append_assoc,List.singleton_append,List.cons_append] at h
    rw [List.all_cons,Bool.and_eq_true] at h
    exact h.1
  rw [remaining,if_pos rfl,carry,List.replicate_zero,batch,Ring.circuit,Ring.lead] at h
  simp only [List.append_assoc,List.singleton_append,List.cons_append] at h
  exact begins a h

theorem westOne (b : Op) (x : Row) : remaining b x (-1)=true := by
  have h := command (op:=b) (y:=x) (x:=remaining b x) (fun _ _ => rfl)
  have a := h 18 (by decide)
  exact a.symm.trans (by cases b <;> decide)

theorem exposed (g : Round x i op y) :
    run x 64233 2446=(!op) ∧ run x 64233 2447=true := by
  have a := g.ring
  rw [stage] at a
  have d := loop (k:=17) (y:=remaining op (back op y)) a
  have u := command (op:=op) (y:=back op y) d.base
  have f := u 17 (by decide)
  have r := u 18 (by decide)
  rw [frame,mount,HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view] at f r
  exact ⟨f.symm.trans (by cases op <;> decide),r.symm.trans (by cases op <;> decide)⟩

theorem operation (g : Station.Ready x p n i) (k : Nat) : bit x k=(!(p (n+k))) := by
  rw [bit,run_add]
  exact (exposed (g.after k).round).1

theorem oneCell (g : Station.Ready x p n i) {t : Nat} (h : detector.fires (run x t)) :
    ∃ k, k≤t/period ∧
      ∀ ⦃z q⦄,Station.Ready z q n i → bit z k=bit x k → detector.fires (run z t) := by
  obtain ⟨j,l,a,b⟩ := decisive g h
  refine ⟨j-n,by unfold period at *;omega,?_⟩
  intro z q r d
  rw [operation r,operation g,Nat.add_sub_of_le l] at d
  exact b r (by simpa using d)

end Rule30.ForwardLoom.Bobbin.Lanes
