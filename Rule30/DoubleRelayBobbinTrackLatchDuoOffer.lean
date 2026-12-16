import Rule30.DoubleRelayBobbinTrackLatchDuoOfferBoard

/-! An arbitrary finite waiting bank with two terminal ANDs.
All reached values are carried by site 17 and any one is independently
intervenable at the instant it is sensed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

variable {p : Inputs} {k m : Nat} {a b c d : Bool}

def last (m : Nat) (a b : Bool) := if a && b then 40+26*m else 42+26*m

theorem final (h : prior p m) (a b c d : Bool) (t : Nat) :
    first (board p m a b c d) t ↔
      ((a && b) || (c && d))=true ∧ t=11*last m a b+29 := by
  have f := tail h a b c d
  have z := (prepared p m a b c d).opened.ready.armed
  have w (e : ((a && b) || (c && d))=true) :
      first (board p m a b c d) (11*last m a b+29) := by
    have y := f.2.2.2 e
    rw [Column.time z] at y
    rw [show 11*last m a b+29=Twin.date 0 (position m) (a && b)-1+2 by
      unfold last Twin.date position; split <;> omega]
    exact y
  constructor
  · intro r
    have e := f.1.mp ((Column.equivalence z).mpr r.rings)
    exact ⟨e,r.unique (w e)⟩
  rintro ⟨e,rfl⟩
  exact w e

theorem early (h : prior p m) (a b c d : Bool) :
    Free (run (board p m a b c d) (440+286*m)) ∧
    run (board p m a b c d) (440+286*m) 17=(a && b) := by
  have g := prepared p m a b c d
  have f : Clear (board p m a b c d) (40+26*m) := by
    intro t l e
    have y := ((final h a b c d t).mp e).2
    unfold last at y
    split at y <;> omega
  rw [show 440+286*m=11*(40+26*m) by omega]
  refine ⟨g.west f,Bool.eq_iff_iff.mpr ?_⟩
  change read (board p m a b c d) (40+26*m)=true ↔ _
  rw [g.sensed f,final h,last]
  cases a && b <;> simp <;> omega

theorem late (h : prior p m) (u : (a && b)=false) (c d : Bool) :
    Free (run (board p m a b c d) (462+286*m)) ∧
    run (board p m a b c d) (462+286*m) 17=(c && d) := by
  have g := prepared p m a b c d
  have f : Clear (board p m a b c d) (42+26*m) := by
    intro t l e
    have y := ((final h a b c d t).mp e).2
    rw [last,u,if_neg (by decide)] at y
    omega
  rw [show 462+286*m=11*(42+26*m) by omega]
  refine ⟨g.west f,Bool.eq_iff_iff.mpr ?_⟩
  change read (board p m a b c d) (42+26*m)=true ↔ _
  rw [g.sensed f,final h,last,u]
  simp

theorem complete (p : Inputs) (m : Nat) (a b c d : Bool) (n : Nat) :
    Decision (board p m a b c d) n ↔
      (∃k,k<m ∧ Failed p k ∧ n=index k) ∨
      (prior p m ∧ ((a && b) || (c && d))=true ∧ n=last m a b) := by
  rw [(prepared p m a b c d).decision]
  constructor
  · intro z
    by_cases s : prior p m
    · obtain ⟨e,l⟩ := (final s _ _ _ _ _).mp z
      exact .inr ⟨s,e,by omega⟩
    left
    apply Classical.byContradiction
    intro e
    apply s
    intro j l
    cases b1 : go p j
    · obtain ⟨k,r,w⟩ := first_failure b1
      have g := z.unique (skipped (by omega : k<m) w a b c d)
      exact False.elim (e ⟨k,by omega,w,by unfold index;omega⟩)
    rfl
  rintro (⟨k,l,e,rfl⟩|⟨h,l,rfl⟩)
  · rw [show 11*index k+29=40+286*k by unfold index;omega]
    exact skipped l e a b c d
  exact (final h _ _ _ _ _).mpr ⟨l,rfl⟩

theorem safe (p : Inputs) (m : Nat) (a b c d : Bool) :
    Column.Heartbeat.intact (board p m a b c d) ↔
      prior p m ∧ (a && b)=false ∧ (c && d)=false := by
  rw [Column.Heartbeat.exact_clock (prepared p m a b c d).opened.ready.armed]
  constructor
  · intro z
    have h : prior p m := by
      intro j l
      cases y : go p j
      · obtain ⟨k,r,w⟩ := first_failure y
        exact False.elim (z (skipped (by omega : k<m) w a b c d).rings)
      rfl
    refine ⟨h,?_⟩
    have f := (tail h a b c d).2.1.mp
      ((Column.Heartbeat.exact_clock (prepared p m a b c d).opened.ready.armed).mpr z)
    exact Bool.or_eq_false_iff.mp f
  rintro ⟨h,u,v⟩
  exact (Column.Heartbeat.exact_clock (prepared p m a b c d).opened.ready.armed).mp
    ((tail h a b c d).2.1.mpr (Bool.or_eq_false_iff.mpr ⟨u,v⟩))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
