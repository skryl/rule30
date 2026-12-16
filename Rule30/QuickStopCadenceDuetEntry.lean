import Rule30.QuickStopCadenceDuetSwitch

/-! The first six separate one-pin changes result in actual alarms. On any of the first three pairs, changing the same pin again at the following command prevents all alarms. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Port.Queue (Stable Safe quiet)

def seedAt (k : Nat) := Chime.after (bits false true) (11*k) (mask k) (11*k)
def back (n : Nat) := Chime.after (seedAt (2*n)) 11 (mask (2*n+1)) 11

private theorem mask_ok (k t : Nat) : mask k%2^(20+t-t)=0 := by
  rw [Nat.add_sub_cancel]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 20≤44+11*k))

theorem clear_base (i : Nat) : issued base i=false := by
  have p : Primed base := init false true
  have q : Stable base := silent
  exact Bool.eq_false_iff.mpr (fun b => p.exact.1.mpr ⟨i,b⟩ ⟨0,fun t _ => by rw [q,q,period]⟩)

theorem entry (k : Nat) :
    Primed (switched k) ∧ ∀ w,Upper (switched k) w (seedAt k) := by
  have m (w : Nat) := Chime.transfer (init false true) (n:=w) (east _ _)
    (k:=k) (fun i _ => clear_base i) (Nat.le_refl _) (mask_ok k (11*k))
  have v : Chime.restart (board false true) (11*k) (mask k) (11*k)=switched k := by
    rw [Chime.offset _ (Nat.le_refl _),Nat.sub_self,run];rfl
  exact ⟨v ▸ (m 0).1,fun w => v ▸ (m w).2.1⟩

theorem backEntry (n : Nat) (h : n<3) :
    Primed (restored n) ∧ ∀ w,Upper (restored n) w (back n) := by
  have c : ∀ i : Fin 3,clear (seedAt (2*i.val)) 1=true := by decide +kernel
  have a := entry (2*n)
  have p := (a.1.path (w:=27) (a.2 _) (by decide) (c ⟨n,h⟩)).2.2
  have m (w : Nat) := Chime.transfer a.1 (n:=w) (a.2 _) p (Nat.le_refl _) (mask_ok (2*n+1) 11)
  have v : Chime.restart (switched (2*n)) 11 (mask (2*n+1)) 11=restored n := by
    rw [Chime.offset _ (Nat.le_refl _),Nat.sub_self,run];rfl
  exact ⟨v ▸ (m 0).1,fun w => v ▸ (m w).2.1⟩

def delayToIssue (k : Nat) := [13,34,17,16,40,17][k]?.getD 0
def clearBeat (n : Nat) := [12,37,41][n]?.getD 0
def index (n : Nat) := [6,2,16][n]?.getD 0
def due (k : Nat) := 11*k+(11*delayToIssue k+32)

set_option maxRecDepth 8500
set_option maxHeartbeats 22000000

theorem catches (k : Nat) (h : k<6) :
    Map.Loss (switched k) (11*delayToIssue k+32) := by
  have m : ∀ j : Fin 6,clear (seedAt j.val) (delayToIssue j.val)=true ∧
      choose (sample (Port.raw (seedAt j.val) (delayToIssue j.val)))=2 := by decide +kernel
  exact Duplex.alarm_of (entry k).1 ((entry k).2 _) (m ⟨k,h⟩)

theorem quiet_again (n : Nat) (h : n<3) : Stable (restored n) := by
  have m : ∀ j : Fin 3,Safe (back j.val) (clearBeat j.val) (index j.val) := by decide +kernel
  exact quiet (backEntry n h).1 ((backEntry n h).2 _) (m ⟨n,h⟩)

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
