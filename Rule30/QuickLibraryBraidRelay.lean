import Rule30.QuickLibraryBraidDepth

/-!
After the incoming address, an actual 1 to 0 transition on the
upper neighboring ray is guaranteed. It gives two consecutive ticks
at which A is toggled, then the written A controls a change of B.
The next load reads exactly the previously written A.
-/
namespace Rule30.Quick.Seven.Library.Braid

variable {x : Row} {a : Bool} {s : Tape} {p n k t : Nat} {r : Int} {d : Drive}

private theorem no_flip
    (a : moving x t (r+1)=moving x (t+1) (r+1))
    (b : moving x (t+1) (r+1)=moving x (t+2) (r+1)) :
    moving x (t+2) r=moving x t r := by
  have u := moving_step x t (r+1)
  have v := moving_step x (t+1) (r+1)
  rw [show r+1+1=r+2 by omega,←a] at u
  rw [show r+1+1=r+2 by omega,←b,←a] at v
  rw [moving_step,moving_step,←a]
  cases e : moving x t (r+1)
  · simp [e] at u v
    simp [u.1,v.1]
  simp

private theorem constant (f : Nat → Bool) (last : f p=f 0)
    (never : ∀ i<p, f i=true → f (i+1)=true) (i : Nat) (le : i≤p) :
    f i=f 0 := by
  have u (a b : Nat) (lo : a≤b) (hi : b≤p) (on : f a=true) : f b=true := by
    induction lo with
    | refl => exact on
    | step lo ih => exact never _ (by omega) (ih (by omega))
  cases e : f 0
  · cases b : f i
    · rfl
    have v := u _ _ le (Nat.le_refl p) b
    rw [last,e] at v
    contradiction
  exact u 0 i (by omega) le e

/-- This two-tick operation works at any even antiperiod. -/
theorem Flip.fall (h : Flip x p r) (even : p%2=0) (t : Nat) :
    ∃ i<p, moving x (t+i) (r+1)=true ∧ moving x (t+i+1) (r+1)=false := by
  let f (i : Nat) := moving x (t+i) (r+1)
  have e : f p=f 0 := by
    dsimp only [f]
    rw [Nat.add_comm t p]
    exact ((h.later t).2 (r+1) (by omega)).symm
  apply Classical.byContradiction
  intro none
  have never (i : Nat) (lt : i<p) (on : f i=true) : f (i+1)=true := by
    cases b : f (i+1)
    · exact False.elim (none ⟨i,lt,on,b⟩)
    rfl
  have same (i : Nat) (lt : i<p) :
      moving x (t+i) (r+1)=moving x (t+i+1) (r+1) :=
    (constant f e never i (by omega)).trans (constant f e never (i+1) lt).symm
  have twice (j : Nat) (le : 2*j≤p) : moving x (t+2*j) r=moving x t r := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show t+2*(j+1)=t+2*j+2 by omega]
      exact (no_flip (same (2*j) (by omega)) (same (2*j+1) (by omega))).trans (ih (by omega))
  have v := twice (p/2) (by omega)
  rw [show t+2*(p/2)=p+t by omega] at v
  exact (h.later t).1 v.symm

structure Relay (x : Row) (p : Nat) (r : Int) (b : Nat) : Prop where
  load : pair (moving x (b+1)) r=(!(moving x b r),!(moving x b (r-1)))
  use : moving x (b+2) (r-1)=(moving x (b+1) (r-1) ^^ moving x (b+1) r)
  reload : moving x (b+p) r=moving x (b+1) r

theorem Flip.relay (h : Flip x p r) (b : Nat) (on : moving x b (r+1)=true)
    (off : moving x (b+1) (r+1)=false) : Relay x p r b := by
  have a : moving x (b+1) r=(!moving x b r) := by
    rw [moving_step,on]
    simp
  have v : moving x (b+1) (r-1)=(!moving x b (r-1)) := by
    rw [moving_step,show r-1+2=r+1 by omega,on]
    simp
  refine ⟨Prod.ext a v,?_,?_⟩
  · rw [moving_step,show r-1+2=r+1 by omega,show r-1+1=r by omega,off,Bool.or_false]
  rw [Nat.add_comm b p,h.inverts,a]

theorem Relay.net {b : Nat} (h : Relay x p r b) :
    moving x (b+2) (r-1)=(moving x b (r-1) ^^ moving x b r) := by
  have u := h.load
  simp only [pair,Prod.mk.injEq] at u
  rw [h.use,u.1,u.2]
  cases moving x b r <;> cases moving x b (r-1) <;> rfl

theorem Site.restored (h : Site x s a n k r t d) (m : Nat) :
    Loaded (run x (visit n m)) (↑(visit n m)) a s k := by
  apply h.loaded.copy
  intro i lo _
  have e := h.pulse.returns 0 m i (by have u := h.touch.lower;unfold origin at u;omega)
  rw [Nat.add_zero,moving_zero,moving] at e
  rw [Int.zero_add,Int.add_comm]
  exact e

/-- The same delay from the first address interaction works at
every visit to this site. It is determined by the upper rays. -/
theorem Site.relay (h : Site x s a n k r t d) :
    ∃ i<interval n, ∀ m,
      Relay x (interval n) r (visit n m+time k+t+i) := by
  obtain ⟨i,lt,on,off⟩ := h.pulse.fall (by unfold interval;omega) (time k+t)
  refine ⟨i,lt,?_⟩
  intro m
  apply h.pulse.relay
  · rw [show visit n m+time k+t+i=m*interval n+(time k+t+i) by unfold visit;omega,
      h.pulse.returns _ m _ (by omega)]
    exact on
  rw [show visit n m+time k+t+i+1=m*interval n+(time k+t+i+1) by unfold visit;omega,
    h.pulse.returns _ m _ (by omega)]
  exact off

end Rule30.Quick.Seven.Library.Braid
