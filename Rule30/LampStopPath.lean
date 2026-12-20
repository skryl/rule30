import Rule30.LampStopLock

/-!
A single diagnostic change on an accepting orbit survives *all* later
live passes. Each later affected cell is itself a fresh control write.
At the turn the same change also suppresses the physical decision.
-/
namespace Rule30.LampStop
open Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

abbrev Film := Nat → Row

/-- On a separate copy close the gate just after pass m (numbered from
zero), including the whole preceding history to test windows at the join. -/
def trial (x : Row) (j : Int) (m : Nat) : Film :=
  let t := 11*(m+1)
  fun u => if u<t then run x u else run (shut (run x t) (j+↑(m+1:Nat))) (u-t)

def hit (f : Film) (t : Nat) :=
  f t 0=true ∧ f (t+1) 0=false ∧ f (t+11) 0=false

variable {x : Row} {j : Int} {w n m : Nat}

theorem allows (h : Ready x j w) (far : 19≤j) (on : heard x) (l : live w n) :
    heard (run x (11*n)) := by
  obtain ⟨t,e⟩ := on
  have ge := afterDecision h far l e
  exact ⟨t-11*n,(delay _ _).mp (by rwa [Nat.add_sub_of_le (by omega : 11*n≤t)])⟩

theorem comparison (h : Ready x j w) (far : 19≤j) (l : live w (m+1)) :
    (∀ t, trial x j m t 0=run (wall j) t 0) ∧
    (∀ t, ¬ hit (trial x j m) t) := by
  obtain ⟨r,a⟩ := h.passes far l
  have same (t : Nat) : trial x j m t 0=run (wall j) t 0 := by
    unfold trial
    split
    · exact untouched (j:=j) (fun i _ => h.head.rail i (by omega))
        (fun _ _ => a _ (by omega)) 0 (by decide)
    next b =>
      rw [shield (closed r) (by omega) _ _ (by decide),run_wall,run_wall,wall,wall,base,base]
      congr 2
      omega
  refine ⟨same,?_⟩
  intro t e
  apply plateQuiet j t
  unfold hit at e
  rwa [same,same,same] at e

theorem carrier (h : Ready x j w) (far : 19≤j) (l : live w (m+1)) (n : Nat)
    (le : m+1≤n) : Present (trial x j m (11*n)) (j+↑n) true := by
  have r := (closed (h.passes far l).1).repeat (n-(m+1))
  simp only [dur,move,↓reduceIte,Int.one_mul] at r
  unfold trial
  rw [if_neg (by omega),show 11*n-11*(m+1)=11*(n-(m+1)) by omega,
    show j+↑n=j+↑(m+1:Nat)+↑(n-(m+1):Nat) by omega]
  exact r

/-- For each later boundary, the changed cell is the same one that a
fresh diagnostic would restore at that boundary. -/
theorem path (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (n+1)) :
    ∃ p, Restore (run x (11*n)) (j+↑n) p ∧
      ∀ m≤n, trial x j m (11*(n+1)) p ≠ run x (11*(n+1)) p := by
  have r := (h.passes far (n:=n) (fun k hk => l k (by omega))).1
  have miss : trigger (word w n)=false :=
    Bool.eq_false_iff.mpr (l n (by omega))
  have y := allows h far on l
  rw [Nat.mul_succ,run_add] at y
  obtain ⟨p,e⟩ := restore r miss y (by omega)
  refine ⟨p,e,?_⟩
  intro m le
  have q := carrier h far (m:=m) (fun k hk => l k (by omega)) (n+1) (by omega)
  have a := q.window 30 (by decide)
  have b := q.window 31 (by decide)
  have d := e.2.1
  rw [←run_add,←Nat.mul_succ] at d
  rcases e.1 with rfl|rfl
  · rw [shut,if_pos (by omega)] at d
    rw [show j+↑(n+1:Nat)+↑(30:Nat)=j+↑n+31 by omega] at a
    rw [←a]
    exact d
  rw [shut,if_neg (by omega),if_pos (by omega)] at d
  rw [show j+↑(n+1:Nat)+↑(31:Nat)=j+↑n+32 by omega] at b
  rw [←b]
  exact d

theorem decision (h : Ready x j w) (far : 19≤j) (l : live w n)
    (turn : done (word w n)) :
    let t := 11*(n+1)
    let p := j+↑n+27
    run x t p=true ∧ ∀ m<n, trial x j m t p=false := by
  dsimp only
  constructor
  · rw [Nat.mul_succ,run_add,(h.passes far l).1.decision]
    exact turn
  intro m le
  have q := carrier h far (m:=m) (fun k hk => l k (by omega)) (n+1) (by omega)
  have a := q.window 26 (by decide)
  rw [show j+↑(n+1:Nat)+↑(26:Nat)=j+↑n+27 by omega] at a
  exact a.symm

end Rule30.LampStop
