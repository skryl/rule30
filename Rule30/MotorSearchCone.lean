import Rule30.MotorSearchProgram

/-! A 125-bit payload prefix fixes all four local tests and any terminal
decision in the first fifteen passes. The rest of the word is untouched
by the verification procedure. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
open Packet (evolve)

variable {v w x y k n q : Nat}

private theorem load_low (h : x%2^125=y%2^125) :
    load x%2^187=load y%2^187 := by
  unfold load
  omega

private theorem modified_low (h : x%2^125=y%2^125) :
    modified x true%2^62=modified y true%2^62 := by
  have lo : advance (middle x)%2^20=advance (middle y)%2^20 :=
    advance_congr (advance_congr (Triple.low _ (by decide) (load_low h)))
  have hi : evolve (change true 45 (evolve (load x) 15)) 7%2^42=
      evolve (change true 45 (evolve (load y) 15)) 7%2^42 := by
    apply evolve_congr
    apply mod_change
    apply evolve_congr
    exact Triple.low _ (by decide) (load_low h)
  unfold modified
  omega

theorem fields_low (h : x%2^125=y%2^125) : fields x=fields y := by
  have a := evolve_congr (n:=46) 15 (Triple.low _ (by decide) (load_low h))
  have b := evolve_congr (n:=43) 29 (Triple.low _ (by decide) (load_low h))
  rw [fields,fields,mod_bits a (show 45<46 by decide),mod_bits b (show 42<43 by decide),
    enabled_low (Triple.low 12 (by decide) h),modified_low h]

private theorem finish_low (h : v%2^(7+12*n)=w%2^(7+12*n)) :
    conclude v n=conclude w n := by
  induction n generalizing v w with
  | zero =>
    have m : v%128=w%128 := h
    have t : trigger v=trigger w := decide_eq_decide.mpr (by omega)
    rw [conclude,conclude,t,show v%4=w%4 by omega]
  | succ n ih =>
    have m : v%128=w%128 := Triple.low 7 (by omega) h
    have t : trigger v=trigger w := decide_eq_decide.mpr (by omega)
    rw [conclude,conclude,t]
    split
    · rfl
    apply ih
    apply advance_congr
    rwa [show 7+12*n+12=7+12*(n+1) by omega]

theorem conclusion_low (h : x%2^125=y%2^125) (le : n≤15) :
    conclude (load x) n=conclude (load y) n :=
  finish_low (Triple.low _ (by omega) (load_low h))

/-- A computational check of every return, retaining the low 125 sites. -/
def view (x : Nat) : Nat → Option Nat
  | 0 => some (x%2^125)
  | k+1 => if enabled x then view (payload x) k else none

theorem viewed (h : view x k=some q) :
    runs x k ∧ state x k%2^125=q := by
  induction k generalizing x with
  | zero => exact ⟨by intro i hi;omega,Option.some.inj h⟩
  | succ k ih =>
    cases d : enabled x
    · simp [view,d] at h
    rw [view,d] at h
    have u := ih h
    refine ⟨?_,u.2⟩
    intro i hi
    cases i with
    | zero => exact d
    | succ i => exact u.1 i (by omega)

theorem transfer (h : x%2^(125+24*k)=y%2^(125+24*k)) (g : view y k=some q) :
    runs x k ∧ state x k%2^125=q := by
  obtain ⟨l,r⟩ := viewed g
  refine ⟨?_,(Route.state_low k h).trans r⟩
  intro i hi
  have e := Route.state_low (n:=12) i (Triple.low _ (by omega) h)
  rw [enabled_low e]
  exact l i hi

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
