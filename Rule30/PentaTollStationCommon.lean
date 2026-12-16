import Rule30.PentaTollStationVisit

/-! Gaps in the translated stream cannot report. The original
slot indices j become exactly the indices embed j, for every
tick of every film satisfying the coupled update. -/
namespace Rule30.Penta.Toll.Station
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

namespace Driver
variable {Q : Type} (u : Driver Q)

theorem headline (j : Nat) :
    (u.alert j && u.stream j && !(u.acc u.stream j))=true ↔
    ∃i,j=u.embed i ∧ u.flag i=true := by
  constructor
  · intro h
    have e := h
    simp only [Bool.and_eq_true] at e
    obtain ⟨i,rfl,_⟩ := (u.supports _).mp e.1.2
    rw [u.holds,u.preserved,alert,u.token] at h
    exact ⟨_,rfl,by rw [u.indicated];exact h⟩
  rintro ⟨i,rfl,q⟩
  rw [u.indicated] at q
  rw [u.holds,u.preserved,alert,u.token]
  exact q

theorem pulse (k : Nat) :
    mark u.roster (u.vals u.stream) (k+1)=true ↔
    ∃j,k=u.D*u.embed j ∧ u.flag j=true := by
  change mark u.cards (u.vals u.stream) _=true ↔ _
  constructor
  · intro a
    obtain ⟨j,h,e,l⟩ := u.splitTurn (k+1)
    rw [e,u.markAt _ _ _ l] at a
    have g : h=1 := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.1.1
    rw [g,decide_eq_true (rfl : (1:Nat)=1),Bool.true_and,u.headline] at a
    obtain ⟨i,rfl,q⟩ := a
    exact ⟨i,by omega,q⟩
  rintro ⟨i,rfl,a⟩
  rw [u.markAt _ _ _ u.wide,decide_eq_true (rfl : (1:Nat)=1),Bool.true_and,u.headline]
  exact ⟨_,rfl,a⟩

end Driver

namespace Driven
variable {Q : Type} {u : Driver Q} {m : Film} (g : Driven u m)
include g

theorem captured (t : Nat) :
    plate.fires (m t) ↔ ∃k,t=anchor k ∧ mark u.roster (u.vals u.stream) (k+1)=true := by
  constructor
  · intro e
    let k := t/period
    let j := t%period
    have b : t=period*k+j := by unfold k j period;omega
    have r : j<period := by unfold j period;omega
    rw [b,g.within _ _ r] at e
    have a := g.visits k
    obtain ⟨p,z,c⟩ := (u.accepts (k+1)).silent
    have f := a.next.installed
    rw [data,z] at f
    have w := Carries.launch (Card.ordinary c) f
    rw [g.advance] at w
    obtain ⟨d,y⟩ := localMatch a.departure w r e
    exact ⟨k,by rw [d] at b;exact b,(Mode.marked ..).mp y⟩
  rintro ⟨k,rfl,q⟩
  exact g.screen.shows ((Mode.marked ..).mpr q)

theorem observed (t : Nat) :
    plate.fires (m t) ↔ ∃j,t=anchor (u.D*u.embed j) ∧ u.flag j=true := by
  rw [g.captured]
  constructor
  · rintro ⟨k,rfl,q⟩
    obtain ⟨j,rfl,e⟩ := (u.pulse k).mp q
    exact ⟨j,rfl,e⟩
  rintro ⟨j,rfl,e⟩
  exact ⟨_,rfl,(u.pulse _).mpr ⟨j,rfl,e⟩⟩

theorem agreement (t : Nat) : sparse m t ↔ plate.fires (m t) := by
  rw [g.screen.taps,g.captured]
  simp only [data,mark,Mode.marked]

theorem accepted :
    (∃t,plate.fires (m t)) ↔ ∃j,u.flag j=true := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨j,_,b⟩ := (g.observed t).mp a
    exact ⟨j,b⟩
  rintro ⟨j,a⟩
  exact ⟨_,(g.observed _).mpr ⟨j,rfl,a⟩⟩

theorem later :
    (∀n,∃t,n≤t ∧ sparse m t) ↔ ∃j,u.flag j=true := by
  constructor
  · intro a
    obtain ⟨t,_,e⟩ := a 0
    exact g.accepted.mp ⟨t,(g.agreement _).mp e⟩
  intro a n
  have b := (Pitch.repeats (Pitch.actual u.p u.c u.d u.s)).mpr a
  obtain ⟨j,r,e⟩ := b n
  have := Nat.le_mul_of_pos_left (u.embed j) u.pos
  have := u.lower j
  exact ⟨anchor (u.D*u.embed j),by unfold anchor period;omega,
    (g.agreement _).mpr ((g.observed _).mpr ⟨j,rfl,e⟩)⟩

end Driven
end Rule30.Penta.Toll.Station
