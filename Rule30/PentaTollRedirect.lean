import Rule30.PentaTollAlarm

/-! To certify a change inside a slot it suffices to check the
departure on that slot and the ordinary transition relation from
the returning packet. The changed film retains all earlier rows. -/
namespace Rule30.Penta.Toll
open Rule30.Two.Feedback.Five (State)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

structure Redirect (x : Row) (m : Film) (p : Program) (s : Nat → State)
    (i t : Nat) (r : Nat → State) : Prop where
  original : Ready x p 0 (s 0)
  natural : Runs p 0 s
  time : period*i≤t ∧ t≤depart i
  earlier : ∀j,j<t → m j=run x j
  later : ∀j,t≤j → ∀k,m (j+k)=run (m j) k
  flight : Boarding (fixed (m (depart i))) (supply p (i+1)) (r 0)
  returns : Runs p (i+1) r

def redirected (s : Nat → State) (i : Nat) (r : Nat → State) (k : Nat) :=
  if k<i then s (k+1) else r (k-i)

variable {x : Row} {m : Film} {p : Program} {s r : Nat → State} {i t : Nat}

theorem Redirect.ready (h : Redirect x m p s i t r) :
    Ready (m (period*(i+1))) p (i+1) (r 0) := by
  have u := h.flight.returned
  have a (v : Row) : drift (fixed v) 59267 4740=run v 59267 := by
    funext j
    rw [coordinate,fixed,Fir.view_run,Fir.view,show -4740+(4740+j)=j by omega]
  rw [show period*(i+1)=depart i+59267 by unfold depart period;omega,h.later _ h.time.2]
  rwa [a] at u

theorem Redirect.screen (h : Redirect x m p s i t r) : Screen m (redirected s i r) := by
  constructor
  · intro k
    rw [redirected]
    by_cases a : k<i
    · rw [if_pos a,h.earlier _ (by
        have b := h.time.1
        unfold depart period at *
        omega)]
      exact ⟨_,h.original.flight h.natural k⟩
    rw [if_neg a]
    by_cases b : k=i
    · subst k;rw [Nat.sub_self];exact ⟨_,h.flight⟩
    obtain ⟨j,rfl⟩ : ∃j,k=i+1+j := ⟨k-(i+1),by omega⟩
    rw [show depart (i+1+j)=period*(i+1)+depart j by unfold depart period;omega,
      h.later _ (by have z := h.time.2;unfold depart period at *;omega),
      show i+1+j-i=j+1 by omega]
    exact ⟨_,h.ready.flight h.returns j⟩
  intro k j l
  by_cases a : k<i
  · have b := h.time.1
    rw [h.earlier _ (by unfold depart period at *;omega),
      h.earlier _ (by unfold depart period at *;omega),run_add]
  exact h.later _ (by have b := h.time.2;unfold depart period at *;omega) _

theorem Redirect.spatial (h : Redirect x m p s i t r) (j : Nat) :
    plate.fires (m j) ↔ ∃k,j=anchor k ∧ redirected s i r k=2 := by
  constructor
  · intro q
    by_cases a : j<t
    · rw [h.earlier j a] at q
      obtain ⟨k,rfl,u⟩ := (h.original.spatial h.natural j).mp q
      refine ⟨k,rfl,?_⟩
      have b := h.time.2
      rw [redirected,if_pos (by unfold anchor depart period at *;omega)]
      exact u
    exact (h.screen.vertical j).mp (follows q (fun _ _ => h.later _ (by omega) _))
  rintro ⟨k,rfl,w⟩
  exact h.screen.shows w

end Rule30.Penta.Toll
