import Rule30.PentaTollEdit

/-! A local description of one replacement and its continuation.
All the films here retain their actual past, with no choice of
an auxiliary predecessor for the edited row. -/
namespace Rule30.Penta.Toll
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {x : Row} {p : Program} {s z : Nat → Five.State} {c : Bool} {i k t : Nat}

structure Override (p : Program) (s z : Nat → Five.State) (i : Nat) (c : Bool) : Prop where
  natural : Runs p 0 s
  prior : ∀k,k≤i → s k=z k
  editable : ∃f b d,p i=Gate.slot f b ∧ s i=Gate.phase (some d) ∧
    z (i+1)=Gate.phase (f (some c))
  after : ∀k,i<k → Carries (p k) (z k) (z (k+1))

theorem Override.takeoff (g : Override p s z i c) (h : Ready x p 0 (s 0)) :
    Boarding (fixed (film x i c (depart i))) (supply p (i+1)) (z (i+1)) := by
  obtain ⟨f,b,d,r,a,w⟩ := g.editable
  have q := (h.after g.natural i).installed
  rw [Nat.zero_add,r,a] at q
  have u := Gate.departed (f:=f) (b:=b) (y:=supply p (i+1)) q c
  rw [w,film,if_neg (by unfold cutAt depart;omega),cutAt,run_add,
    show depart i-(period*i+143)=10127 by unfold depart;omega]
  exact u

theorem Override.ready (g : Override p s z i c) (h : Ready x p 0 (s 0)) (l : i<k) :
    Ready (film x i c (period*k)) p k (z k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=i
    · subst k
      have u := (g.takeoff h).returned
      have a (v : Row) : drift (fixed v) 59267 4740=run v 59267 := by
        funext j
        rw [coordinate,fixed,Fir.view_run,Fir.view,show -4740+(4740+j)=j by omega]
      rw [show period*(i+1)=depart i+59267 by unfold depart period;omega,
        film.resumes (by unfold cutAt depart;omega)]
      rwa [a] at u
    rw [Nat.mul_succ,film.resumes (by unfold cutAt period;omega)]
    exact (ih (by omega)).next (g.after k (by omega))

theorem Override.screen (g : Override p s z i c) (h : Ready x p 0 (s 0)) :
    Screen (film x i c) (fun k => z (k+1)) := by
  constructor
  · intro k
    refine ⟨supply p (k+1),?_⟩
    by_cases e : k<i
    · have u := h.flight g.natural k
      rw [Nat.zero_add,g.prior (k+1) (by omega)] at u
      rw [film,if_pos (by unfold cutAt depart period;omega)]
      exact u
    by_cases a : k=i
    · subst k;exact g.takeoff h
    rw [depart,film.resumes (by unfold cutAt period;omega)]
    exact Carries.launch (g.after k (by omega)) (g.ready h (k:=k) (by omega)).installed
  intro k j l
  by_cases e : k<i
  · rw [film,film,if_pos (by unfold cutAt depart period;omega),
      if_pos (by unfold cutAt depart period;omega),run_add]
  exact film.resumes (by unfold cutAt depart period;omega) _ _ _

theorem Override.spatial (g : Override p s z i c) (h : Ready x p 0 (s 0)) (t : Nat) :
    plate.fires (film x i c t) ↔ ∃k,t=anchor k ∧ z (k+1)=2 := by
  constructor
  · intro q
    by_cases l : t<cutAt i
    · rw [film,if_pos l] at q
      obtain ⟨k,rfl,u⟩ := (h.spatial g.natural t).mp q
      exact ⟨k,rfl,(g.prior (k+1) (by unfold anchor cutAt period at l;omega)).symm.trans u⟩
    exact ((g.screen h).vertical t).mp (follows q (fun _ _ => film.resumes (by omega) _ _ _))
  rintro ⟨k,rfl,w⟩
  exact (g.screen h).shows w

end Rule30.Penta.Toll
