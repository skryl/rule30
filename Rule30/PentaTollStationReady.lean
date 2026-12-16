import Rule30.PentaTollStationSlot

/-! Child pulses travel over the unmasked line. Every high
is a needed pulse, and every high lands on an initially low
command at the very beginning of a new slot. -/
namespace Rule30.Penta.Toll.Station.Driver
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

theorem dueAt (j h : Nat) (l : h<u.D) : u.line.due (u.D*j+h) ↔ h=0 ∧ u.N≤j := by
  change ( (u.D*j+h)%u.D=0 ∧ u.N≤(u.D*j+h)/u.D ) ↔ _
  rw [(u.index j h l).1,(u.index j h l).2]

theorem sourceAt (j h : Nat) (l : h<u.D) : u.line.sender (u.D*j+h)=j-u.N := by
  change (u.D*j+h)/u.D-u.N=_
  rw [(u.index j h l).1]

theorem fromEarlier (j : Nat) (l : u.N≤j) :
    answer u.cards (u.vals u.physical) (j-u.N)=u.physical j := by
  obtain ⟨a,b,e,q⟩ := u.splitTurn (j-u.N)
  rw [e,u.answerAt _ _ _ q]
  have r := u.child a b q
  rw [show u.N+u.D*a+b=j by omega] at r
  exact r.symm

theorem incomingAt (j h : Nat) (l : h<u.D) :
    input u.line u.cards (u.vals u.physical) (u.D*j+h)=
    if h=0 ∧ u.N≤j then u.physical j else false := by
  simp only [input,u.dueAt _ _ l,u.sourceAt _ _ l]
  split
  next a => exact u.fromEarlier j a.2
  rfl

theorem valid : Valid u.line u.cards (u.vals u.physical) := by
  refine ⟨?_,u.next u.physical⟩
  intro k
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [u.incomingAt _ _ l,u.cardsAt _ _ l,u.valsAt _ _ _ l]
  constructor
  · change (u.mode j h).pin _=(decide (h=0) && u.initial j || _)
    rw [u.busy]
    by_cases b : h=0
    · by_cases a : u.N≤j
      · simp [b,a,u.blank j a]
      simp [b,a,u.init j (by omega)]
    simp [b]
  split
  next a =>
    intro _
    simp [card,mode,a.1,u.blank j a.2]
  intro b
  contradiction

end Rule30.Penta.Toll.Station.Driver
