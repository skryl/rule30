import Rule30.BobbinLogicReturnNormalSolve
import Rule30.BobbinLogicReturnNormal
import Rule30.BobbinLogicEnergyOwner

/-! When do the compatible finite solutions lift to one finite
controller action? Exactly when their minimum masses stay bounded.
Even an equation with one word on both sides can fail this test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
open Action (act rep)
open Branch (Same)
open Energy (mass)
set_option Elab.async false

variable {n : Nat} {x y u : Tape} {p q : Template}

def Root (p q : Template) (x : Tape) := Stack.Same (p.fill x) (q.fill x)

theorem Root.limit (d : Regular p q) (g : Root p q x) (n : Nat) :
    Same n x (solution n p q) :=
  unique d (fun s _ => g s) (solve n d)

theorem realize (d : Regular p q) (e : Same n x (solution n p q)) :
    Same n (p.fill x) (q.fill x) :=
  let h := Branch.sameValid n
  h.trans (fill.congr h e p) (h.trans (solve n d) (h.sym (fill.congr h e q)))

theorem absent (z : ¬∃x,Root p q x) (ws : List Tape) :
    ∃n, ∀w ∈ ws, ¬ Same n (p.fill w) (q.fill w) := by
  induction ws with
  | nil => exact ⟨0,by simp⟩
  | cons w ws ih =>
    obtain ⟨n,h⟩ := ih
    have f : ∃m, ¬ Same m (p.fill w) (q.fill w) := by
      apply Classical.byContradiction
      intro no
      refine z ⟨w,fun s => ?_⟩
      apply Classical.byContradiction
      exact fun t => no ⟨s.length,fun a => t (a s rfl)⟩
    obtain ⟨m,b⟩ := f
    refine ⟨n+m,fun x l g => ?_⟩
    rcases List.mem_cons.mp l with rfl|l
    · exact b (g.smaller (by omega))
    exact h _ l (g.smaller (by omega))

theorem diverge (z : ¬∃x,Root p q x) (m : Nat) :
    ∃n,∀k, n≤k → ∀w,Same k (p.fill w) (q.fill w) → m<mass w := by
  obtain ⟨n,e⟩ := absent z (Energy.words (5*m+4))
  refine ⟨n,fun k l w g => ?_⟩
  obtain ⟨v,b,a⟩ := compact w
  have t : Same n w v := fun s _ => b s
  have h := Branch.sameValid n
  apply Classical.byContradiction
  intro small
  apply e v (Energy.contains v _ (by omega))
  exact h.trans (h.sym (fill.congr h t p)) (h.trans (g.smaller l) (fill.congr h t q))

theorem finite_iff (d : Regular p q) :
    (∃x,Root p q x) ↔ ∃m,∀n,∃w, mass w≤m ∧ Same n w (solution n p q) := by
  constructor
  · rintro ⟨x,e⟩
    exact ⟨mass x,fun n => ⟨x,Nat.le_refl _,e.limit d n⟩⟩
  rintro ⟨m,a⟩
  apply Classical.byContradiction
  intro z
  obtain ⟨n,b⟩ := diverge z m
  obtain ⟨w,c,e⟩ := a n
  exact Nat.not_le_of_gt (b n (Nat.le_refl _) w (realize d e)) c

def twice (u : Tape) : Template := ⟨u,[[],[]]⟩

theorem twice.regular (u : Tape) : Regular (twice u) hole := by
  change (2:Digit)≠1
  decide

/-- X = U X X would cancel to U X acting trivially. -/
theorem noTwice (p : 0<mass u) : ¬∃x,Root (twice u) hole x := by
  rintro ⟨x,g⟩
  have z : Stack.Same (u++x) [] := by
    intro s
    have e := g s
    simp only [twice,Template.fill,body,List.nil_append,List.append_nil,hole] at e
    rw [←List.append_assoc,Action.append] at e
    rw [Action.none]
    exact Stack.Countdown.cancel e
  have k := z.vanishes
  rw [Energy.mass.join] at k
  omega

/-- An explicit obstruction to using a short inverse. If the joint
mass of U and X is M, a test at depth (36j+35)M+2 exposes it. -/
theorem twice.bound (h : 0<mass u) (j : Nat) (b : mass u+mass x<5^j)
    (g : Same n ((twice u).fill x) (hole.fill x)) :
    n<(36*j+35)*(mass u+mass x)+2 := by
  have z : Same n (u++x) [] := by
    intro s l
    have e := g s l
    simp only [twice,Template.fill,body,List.nil_append,List.append_nil,hole] at e
    rw [←List.append_assoc,Action.append] at e
    rw [Action.none]
    exact Stack.Countdown.cancel e
  have a : 0<mass (u++x) := by rw [Energy.mass.join];omega
  obtain ⟨s,l,r⟩ := Energy.period (u++x) 0 j a (by
    rw [Nat.pow_zero,Nat.one_mul,Energy.mass.join];exact b)
  rw [Nat.pow_zero,Nat.one_mul,Energy.mass.join] at l
  apply Classical.byContradiction
  intro bad
  have f := z.smaller (m:=s.length) (by omega) s rfl
  have d : 5^(0+1) ∣ 1 := (r 1).mp (by
    rw [Action.rep,Action.rep,List.append_nil,f,Action.none])
  exact (by decide : ¬5^(0+1) ∣ 1) d

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
