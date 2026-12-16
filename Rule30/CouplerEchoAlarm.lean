import Rule30.CouplerEchoTrack

/-! The wire implements the Boolean operation before either detector
can fire. No phase or launch time enters either observer. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)

variable (q : Loop.Setup) (a b : Bool)

theorem wire :
    let x := start q a b
    let T := Loop.span q
    run x T 31=a ∧ run x T 29=(!b) ∧ run x (T+2) 29=(!(a && b)) := by
  have h := ready a b q.k
  dsimp only
  rw [atContact _ _ _ _ (by decide),atContact _ _ _ _ (by decide),
    launched _ _ _ _ _ (by decide)]
  exact ⟨h.contacts.1,h.contacts.2,h.compute.2⟩

theorem positive (g : (a && b)=false) :
    Onset (twice (start q a b)) (Loop.span q+108) ∧
    Onset (literal (start q a b)) (Loop.span q+108) := by
  obtain ⟨l,p⟩ := (ready a b q.k).fire g
  rw [show Loop.span q+108=Loop.span q+74+34 by omega]
  exact first (prior q a b) l p (by decide) (by decide) fun i h =>
    launched _ _ _ _ _ (by omega)

theorem negative (t : Nat) :
    ¬twice (start q true true) t ∧ ¬literal (start q true true) t := by
  apply never (prior q true true) (p:=2) _ _ t
  · rw [idle,restored]
    exact (ready true true q.k).1
  rw [idle,restored]
  exact (ready true true q.k).lock.1

theorem response :
    ((∃t, twice (start q a b) t) ↔ Duo.active a b) ∧
    ((∃t, literal (start q a b) t) ↔ Duo.active a b) := by
  by_cases h : Duo.active a b
  · have v := positive q a b h
    exact ⟨iff_of_true ⟨_,v.1.1⟩ h,iff_of_true ⟨_,v.2.1⟩ h⟩
  obtain ⟨rfl,rfl⟩ := Duo.negative h
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (negative q t).1 g) h,
    iff_of_false (fun ⟨t,g⟩ => (negative q t).2 g) h⟩

end Rule30.Coupler.Echo
