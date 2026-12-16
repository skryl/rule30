import Rule30.HiddenTileHollyApexQuintRun

/-! One finite temporal pattern on a fixed column.
Two consecutive tests eliminate every possible startup match. -/
namespace Rule30.TagRelay.Apex.Bank.Quint
open Rule30.TagRelay.Apex.Beacon.Long (test)
open ForwardLoom.Bobbin (blank)
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

def alarm (x : Row) (t : Nat) := test 56 false x t ∧ test 56 false x (t+period)

theorem rolling (r : Row) (v : Five) (t : Nat) :
    alarm (board r v) t ↔ ∃k,t=arrival k+2109 ∧ atPop v (date k)=[] := by
  constructor
  · intro h
    have q := h.2
    rw [show t+period=start+(t+period-start) by unfold start period;omega,after] at q
    obtain ⟨k,z,_⟩ := q
    have l : start≤t := by unfold start period at *;omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨i,u,p⟩ := (after r v d).mp h.1
    exact ⟨i,by unfold arrival;omega,p⟩
  rintro ⟨k,rfl,e⟩
  constructor
  · rw [arrival,Nat.add_assoc,after]
    exact ⟨k,rfl,e⟩
  rw [show arrival k+2109+period=start+(period*(k+1)+2109) by unfold arrival period;omega,
    after]
  exact ⟨k+1,rfl,by rw [show date (k+1)=date k+42 by unfold date;omega];exact blank _ _ _ e⟩

theorem repeated (r : Row) (v : Five) (cutoff : Nat) :
    (∃t,cutoff≤t ∧ alarm (board r v) t) ↔ ∃i,atPop v i=[] := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨k,_,e⟩ := (rolling r v t).mp h
    exact ⟨_,e⟩
  rintro ⟨i,e⟩
  refine ⟨arrival (i+cutoff)+2109,by unfold arrival period;omega,(rolling _ _ _).mpr ⟨_,rfl,?_⟩⟩
  have h := blank _ _ (date (i+cutoff)-i) e
  rwa [Nat.add_sub_of_le (by unfold date;omega)] at h

theorem firstAlarm (r : Row) (v : Five) (l : stop v≠0) :
    let t := arrival (rank (initial v))+2109
    alarm (board r v) t ∧ ∀s,s<t → ¬alarm (board r v) s := by
  have h := gate v
  constructor
  · exact (rolling _ _ _).mpr ⟨_,rfl,(times _ _).mpr ⟨l,by omega⟩⟩
  intro s a e
  obtain ⟨k,z,p⟩ := (rolling _ _ _).mp e
  have n := ((times _ _).mp p).2
  unfold arrival period date at *
  omega

end Rule30.TagRelay.Apex.Bank.Quint
