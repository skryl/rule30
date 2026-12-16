import Rule30.PentaTollStationPad

/-! Every occupied slot is supplied either by the finite
preload or by one previous pulse. The sets are disjoint. -/
namespace Rule30.Penta.Toll.Station.Driver
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def sends := answer u.cards (u.vals u.stream)
def raised (j : Nat) := decide (u.c.size≤j) && u.sends (j-u.c.size)

theorem sent (j h : Nat) (l : h<u.D) :
    u.sends (u.D*u.embed j+h)=u.physical (u.N+u.D*j+h) := by
  rw [sends,u.answerAt _ _ _ l,u.child _ _ l,u.holds,u.preserved,test,test,u.token]

theorem late (j : Nat) :
    u.raised j=true ↔ ∃i,u.N≤i ∧ u.embed i=j ∧ u.physical i=true := by
  rw [raised,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,t⟩
    obtain ⟨a,h,e,l⟩ := u.splitTurn (j-u.c.size)
    rw [e] at t
    have b := t
    rw [sends,u.answerAt _ _ _ l,Bool.and_eq_true] at b
    obtain ⟨i,rfl,_⟩ := (u.supports _).mp b.1
    rw [u.sent _ _ l] at t
    exact ⟨_,by omega,by rw [u.follows _ _ l];omega,t⟩
  rintro ⟨i,l,rfl,t⟩
  obtain ⟨a,h,rfl,e⟩ := u.splitLater i l
  rw [u.follows _ _ e,Nat.add_assoc,Nat.add_sub_cancel_left,u.sent _ _ e]
  exact ⟨by omega,t⟩

theorem either (j : Nat) : u.stream j=(u.preload j || u.raised j) := by
  apply Bool.eq_iff_iff.mpr
  rw [u.supports,Bool.or_eq_true,u.present,u.late]
  constructor
  · rintro ⟨i,g,a⟩
    by_cases l : i<u.N
    · exact Or.inl ⟨i,l,g,a⟩
    exact Or.inr ⟨i,by omega,g,a⟩
  rintro (⟨i,_,b⟩|⟨i,_,b⟩) <;> exact ⟨i,b⟩

theorem exclusive (j : Nat) (h : u.raised j=true) : u.preload j=false := by
  obtain ⟨a,l,e,_⟩ := (u.late j).mp h
  have := u.lower a
  exact u.past j (by omega)

end Rule30.Penta.Toll.Station.Driver
