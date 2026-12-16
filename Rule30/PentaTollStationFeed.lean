import Rule30.PentaTollStationDriven

/-! Each slot sees exactly the right symbol. This uses the
preload OR the return pulse even at late times when both
channels are live. Nothing masks either input. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

theorem dueShared (j h : Nat) (l : h<u.D) :
    u.shared.due (u.D*j+h) ↔ h=0 ∧ u.c.size≤j := by
  change ( (u.D*j+h)%u.D=0 ∧ u.c.size≤(u.D*j+h)/u.D ) ↔ _
  rw [(u.index j h l).1,(u.index j h l).2]

theorem atSlot (j h : Nat) (l : h<u.D) :
    initialMask u.D u.preload (period*(u.D*j+h))=(decide (h=0) && u.preload j) := by
  apply Bool.eq_iff_iff.mpr
  rw [initialMask_iff _ u.pos,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,e,b⟩
    have a : u.D*j+h=u.D*i := by unfold period at e;omega
    have q := u.index j h l
    rw [a,Nat.mul_div_cancel_left _ u.pos,Nat.mul_mod_right] at q
    exact ⟨q.2.symm,q.1 ▸ b⟩
  rintro ⟨rfl,a⟩
  exact ⟨_,rfl,a⟩

theorem onReturn (j h : Nat) (l : h<u.D) :
    input u.shared u.roster (u.vals u.stream) (u.D*j+h)=(decide (h=0) && u.raised j) := by
  have e : u.shared.sender (u.D*j+h)=j-u.c.size := by
    change (u.D*j+h)/u.D-u.c.size=_
    rw [(u.index j h l).1]
  simp only [input,u.dueShared _ _ l,e,raised]
  by_cases a : h=0
  · by_cases b : u.c.size≤j
    · rw [if_pos ⟨a,b⟩,decide_eq_true a,decide_eq_true b];rfl
    simp [b]
  simp [a]

theorem accepts (k : Nat) :
    (u.roster k).Admit (input u.shared u.roster (u.vals u.stream) k ||
      initialMask u.D u.preload (period*k)) (u.vals u.stream k) := by
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [u.atSlot _ _ l,u.onReturn _ _ l,u.rosterAt _ _ l,u.valsAt _ _ _ l]
  constructor
  · change (u.mode j h).pin _=(false || _)
    rw [u.busy]
    by_cases b : h=0
    · simp [b,u.either j,Bool.or_comm]
    simp [b]
  intro a
  have e : h=0 := by
    apply Decidable.byContradiction
    intro q
    simp [q] at a
  simp [mode,e]

theorem returnAt (m : Film) (k : Nat)
    (q : ∀i,i<k → m (period*i+8) (-1)=answer u.roster (u.vals u.stream) i) :
    u.shared.voltage m (period*k)=input u.shared u.roster (u.vals u.stream) k := by
  rw [Line.voltage,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by unfold period;decide),
    input]
  by_cases e : u.shared.due k
  · rw [if_pos ⟨rfl,e⟩,if_pos e]
    exact q _ (Line.earlier e)
  simp [e]

end Rule30.Penta.Toll.Station.Driver
