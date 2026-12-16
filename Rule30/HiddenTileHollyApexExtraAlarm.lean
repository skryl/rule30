import Rule30.HiddenTileHollyApexExtraRun

/-! An unclocked fixed-column alarm, valid from time zero.
The second match rules out false triggers in the loading sequence. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.TagRelay.Apex.Beacon.Long (test)
open ForwardLoom.Bobbin (blank)
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

def alarm (x : Row) (t : Nat) := test 56 false x t ∧ test 56 false x (t+4*period)

private theorem earlier (r : Row) (v : Nibble) (k s : Nat)
    (l : k<8) (w : s+6≤27334) (d : s≠2109) :
    ¬test 56 false (board r v) (warm k+s) := by
  intro g
  rw [Beacon.Long.shift] at g
  have z := Beacon.Long.front g (Fixed.tone (phase (turn v k))) s (by
    intro j h
    exact Beacon.hears (r:=Cross.reader) (n:=2797)
      (y:=Cross.supply (Rule30.TagRelay.Sixteen.Switch.issue Bank.script
        (Lift.supply (chain (7-k)))))
      (before r v k l) (by decide) (by omega))
  exact d ((Fixed.unique _ _).mp z).2

theorem rolling (r : Row) (v : Nibble) (t : Nat) :
    alarm (board r v) t ↔ ∃k,t=arrival k+2109 ∧ atPop v (date k)=[] := by
  constructor
  · intro h
    by_cases l : start≤t
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨k,z,p⟩ := (after r v d).mp h.1
      exact ⟨k,by unfold arrival;omega,p⟩
    have q := h.2
    rw [show t+4*period=start+(t+4*period-start) by unfold start period;omega,after] at q
    obtain ⟨k,z,_⟩ := q
    unfold start period at *
    have a : t=222904 ∨ t=136877 ∨ t=50850 := by omega
    exfalso
    rcases a with rfl|rfl|rfl
    · exact earlier r v 6 5886 (by decide) (by decide) (by decide) h.1
    · exact earlier r v 3 26011 (by decide) (by decide) (by decide) h.1
    · exact earlier r v 1 10752 (by decide) (by decide) (by decide) h.1
  rintro ⟨k,rfl,e⟩
  constructor
  · rw [arrival,Nat.add_assoc,after]
    exact ⟨k,rfl,e⟩
  rw [show arrival k+2109+4*period=start+(period*(k+4)+2109) by unfold arrival period;omega,
    after]
  exact ⟨k+4,rfl,by rw [show date (k+4)=date k+20 by unfold date;omega];exact blank _ _ _ e⟩

theorem repeated (r : Row) (v : Nibble) (cutoff : Nat) :
    (∃t,cutoff≤t ∧ alarm (board r v) t) ↔ ∃i,atPop v i=[] := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨k,_,e⟩ := (rolling r v t).mp h
    exact ⟨_,e⟩
  rintro ⟨i,e⟩
  refine ⟨arrival (i+cutoff)+2109,by unfold arrival period;omega,(rolling _ _ _).mpr ⟨_,rfl,?_⟩⟩
  have h := blank _ _ (date (i+cutoff)-i) e
  rwa [Nat.add_sub_of_le (by unfold date;omega)] at h

def firstMark (v : Nibble) := arrival ((stop v+4)/5-9)+2109

theorem firstAlarm (r : Row) (v : Nibble) (l : stop v≠0) :
    alarm (board r v) (firstMark v) ∧ ∀s,s<firstMark v → ¬alarm (board r v) s := by
  have h : 45≤stop v := by
    exact (by decide +kernel : ∀i : Nibble,stop i≠0 → 45≤stop i) v l
  constructor
  · exact (rolling _ _ _).mpr ⟨_,rfl,(times _ _).mpr ⟨l,by unfold date;omega⟩⟩
  intro s a e
  obtain ⟨k,z,p⟩ := (rolling _ _ _).mp e
  have n := ((times _ _).mp p).2
  unfold firstMark arrival period date at *
  omega

end Rule30.TagRelay.Apex.Bank.Extra
