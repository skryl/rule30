import Rule30.MovingLinkAngle

/-! The same conditional comparison excludes schedules with a bounded
timing error, even when the individual repair delays vary. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d : Int} {r : Nat}

theorem fixed (D : Drop) (h : Course.Steps x d r) : r≤31376 := by
  apply Classical.byContradiction
  intro l
  have z := (h 21105 (by omega)).damaged
  obtain ⟨i,b,e⟩ := upperWitness (j:=21105) (by decide) z
  obtain ⟨u,v,_,g,w,k⟩ := descend (n:=4253) D e (by decide)
  let q := u/53
  let c := u%53
  have a := ((h q (by unfold q;omega)).quiet.1 c (by unfold c;omega)).1
  rw [←run_add] at a
  rw [show u=53*q+c by unfold q c;omega] at w
  have y := lowerBound (j:=q) (by omega) a w
  unfold rank at k
  unfold q at y
  omega

structure March (x : Row) (d : Int) (s : Nat → Nat) : Prop where
  start : s 0=0
  later : ∀ j, s j<s (j+1)
  phase : ∀ j, s j%13=j%13
  clean : ∀ j, trace (run x (s j)) (d+41*↑j) 11 (s (j+1)-s j)
  damaged : ∀ j, ¬Lower (run x (s j)) (d+41*↑j+41) 10

variable {s : Nat → Nat}

theorem March.index (h : March x d s) (j : Nat) : j≤s j := by
  induction j with
  | zero => omega
  | succ j ih => exact Nat.lt_of_le_of_lt ih (h.later j)

theorem March.cover (h : March x d s) (t : Nat) :
    ∃ j, s j≤t ∧ t<s (j+1) := by
  induction t with
  | zero => exact ⟨0,Nat.le_of_eq h.start,h.index 1⟩
  | succ t ih =>
    obtain ⟨j,e,f⟩ := ih
    by_cases q : t+1<s (j+1)
    · exact ⟨j,by omega,q⟩
    have := h.later (j+1)
    exact ⟨j+1,by omega,by omega⟩

theorem March.rate (D : Drop) (h : March x d s) (C : Nat)
    (l : ∀ j, s j≤53*j+C) (j : Nat) :
    s j / 263 + 41*s j ≤ 4252 + 41*C + 2173*j := by
  have a : ∀ t i, Wrong x (origin d) t i → 53*d-2079-41*↑C≤rank t i := by
    intro t i w
    obtain ⟨m,e,f⟩ := h.cover t
    have b := ((h.clean m).1 (t-s m) (by omega)).1
    rw [←run_add] at b
    have u := lowerBound (h.phase m) b (by rwa [Nat.add_sub_of_le e])
    have v := l (m+1)
    unfold rank
    omega
  obtain ⟨i,u,w⟩ := upperWitness (h.phase j) (h.damaged j)
  have b := escapes D _ a w
  unfold rank at b
  omega

theorem variableDelay (D : Drop) (h : March x d s) (C : Nat)
    (l : ∀ j, s j≤53*j+C) (u : ∀ j, 53*j≤s j+C) : False := by
  let n := 263*(4253+82*C)
  have a := March.rate D h C l n
  have b := u n
  have e := h.index n
  unfold n at a b e
  omega

end Rule30.MovingLink.Angle
