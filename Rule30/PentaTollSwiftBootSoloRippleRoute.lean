import Rule30.PentaTollSwiftBootSoloRippleCapacity
import Rule30.PentaTollSwiftBootSoloRippleStrip

/-! During a common input prefix the reflected stations agree at
every pickup throughout the western half-line through site 220.
A later disagreement has a path through the region strictly to
the east at each such date. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def slot (x : Row) (j : Nat) := run x (69537*j) 4
def flight (j : Nat) := 69537*j+69193
def flat : List (Bool × Bool) → List Bool
  | [] => []
  | u::us => u.1::u.2::flat us

variable {x y : Row} {s : List (Bool × Bool)}

theorem slotAt (v : levels x s) (j : Nat) (l : j<2*s.length) :
    (flat s)[j]?=some (slot x j) := by
  induction s generalizing x j with
  | nil => simp at l
  | cons u us ih =>
    obtain ⟨a,b,c⟩ := v
    rw [List.length_cons] at l
    cases j with
    | zero =>
      rw [flat,List.getElem?_cons_zero,←a]
      rfl
    | succ j =>
      cases j with
      | zero =>
        rw [flat,List.getElem?_cons_succ,List.getElem?_cons_zero,←b]
        rfl
      | succ j =>
        rw [flat,List.getElem?_cons_succ,List.getElem?_cons_succ,ih c _ (by omega),slot,slot,
          show 69537*(j+1+1)=139074+69537*j by omega,run_add x 139074]
        rfl

theorem markSlot (x : Row) (j : Nat) : marker x j=slot x (2*j+1) := by
  rw [marker,flag,state,slot,←run_add,show 139074*j+69537=69537*(2*j+1) by omega]

theorem copySlot (h : Active x) (j : Nat) :
    run x (flight j) 220=slot x (j+1) := by
  rw [flight,slot,Nat.mul_succ,run_add x (69537*j) 69193,run_add x (69537*j) 69537]
  exact (upstream (h.always j)).symm

theorem phase (h : Active x) (g : Active y) (q : x 5=y 5) (n : Nat)
    (s : ∀j,j<n → slot x j=slot y j) :
    run x (69537*n) 5=run y (69537*n) 5 := by
  induction n with
  | zero => exact q
  | succ n ih =>
    have v := ih (fun j l=>s j (by omega))
    rw [Nat.mul_succ,run_add,run_add,(h.always n).advance.2,(g.always n).advance.2,v]
    rw [←slot,←slot,s n (by omega)]

theorem common (h : Active x) (g : Active y) (q : x 5=y 5) (n : Nat)
    (s : ∀j,j<n+2 → slot x j=slot y j) (k : Int) (l : k≤220) :
    run x (flight n) k=run y (flight n) k := by
  by_cases z : k=220
  · subst k
    rw [copySlot h,copySlot g,s _ (by omega)]
  have f := phase h g q n (fun j u=>s j (by omega))
  have b : run x (69537*n) 4=run y (69537*n) 4 := s n (by omega)
  rw [flight,run_add,run_add,Attach.landed (h.always n).fly,Attach.landed (g.always n).fly]
  simp only [Attach.board,if_pos (show k<220 by omega),f,b]

def trackVia (x y : Row) (i : Int) (u v : Nat) :=
  ∃z : Int,220<z ∧ z≤220+↑(v-u) ∧ EyeLatch.Trail x y i u z ∧
    EyeLatch.Trail (run x u) (run y u) z (v-u) 220

theorem travels (h : Active x) (g : Active y) (q : x 5=y 5) {i : Int}
    (initial : ∀j : Int,x j≠y j ↔ j=i) {n : Nat}
    (s : ∀j,j<n+1 → slot x j=slot y j) (d : slot x (n+1)≠slot y (n+1))
    (j : Nat) (l : j<n) : trackVia x y i (flight j) (flight n) := by
  have e : run (run x (flight j)) (flight n-flight j) 220≠
      run (run y (flight j)) (flight n-flight j) 220 := by
    rw [←run_add,←run_add,show flight j+(flight n-flight j)=flight n by unfold flight;omega,
      copySlot h,copySlot g]
    exact d
  obtain ⟨z,r,a⟩ := EyeLatch.follows e
  obtain ⟨k,b,c⟩ := EyeLatch.follows r
  have m := (initial k).mp b
  subst k
  have u : ¬z≤220 := fun l'=>r (common h g q j (fun t k=>s t (by omega)) z l')
  have := EyeLatch.bounds a
  exact ⟨z,by omega,by omega,c,a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
