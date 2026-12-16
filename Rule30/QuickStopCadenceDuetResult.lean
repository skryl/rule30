import Rule30.QuickStopCadenceDuetStream
import Rule30.QuickStopCadenceDuetLimit

/-! A complete response curve for single moving writes at any heartbeat. Each of the three responsive laps can also be cancelled on its second beat. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

def watch (k t : Nat) :=
  if t<11*k then run base t else run (switched k) (t-11*k)
def patch (n t : Nat) :=
  if t<11*(2*n+1) then watch (2*n) t else run (restored n) (t-11*(2*n+1))

variable {k n t : Nat}

theorem awaiting (l : t<due k) : watch k t 3=idle t := by
  rw [watch]
  split
  · exact silent t
  by_cases h : k<6
  · rw [(catches k h).1 _ (by unfold due at l;omega),idle,idle,
      show (t-11*k)%11=t%11 by omega]
  rw [ignored (by omega : 6≤k),idle,idle,show (t-11*k)%11=t%11 by omega]

theorem lost (h : 6≤k) (t : Nat) : watch k t 3=idle t := by
  rw [watch]
  split
  · exact silent t
  rw [ignored h,idle,idle,show (t-11*k)%11=t%11 by omega]

/-- This equivalence concerns a single pin inversion on one chosen beat.
The tape empties for every choice of beat. The alarm has a finite window. -/
theorem reception (k t : Nat) : Tandem.alarm (watch k) t ↔ k<6 ∧ t=due k := by
  by_cases h : k<6
  · by_cases l : t<due k
    · exact iff_of_false (Tandem.quiet (fun _ e => awaiting (by omega))) (by omega)
    have m (u : Nat) (a : 11*k≤u) : watch k u=run (switched k) (u-11*k) :=
      if_neg (by omega)
    unfold due at l ⊢
    rw [Tandem.alarm,m _ (by omega),m _ (by omega),m _ (by omega),m _ (by omega),m _ (by omega),
      show t-4-11*k=t-11*k-4 by omega,show t-3-11*k=t-11*k-3 by omega,
      show t-2-11*k=t-11*k-2 by omega,show t-1-11*k=t-11*k-1 by omega,
      show (4≤t)=(4≤t-11*k) by apply propext;omega]
    exact ((catches k h).2.1 _).trans (by omega)
  exact iff_of_false (Tandem.quiet (fun j _ => lost (by omega) j)) (by omega)

theorem saved (h : n<3) (t : Nat) : patch n t 3=idle t := by
  rw [patch]
  split
  · apply awaiting
    unfold due;omega
  rw [quiet_again n h,idle,idle,show (t-11*(2*n+1))%11=t%11 by omega]

theorem annulled (h : n<3) (t : Nat) : ¬Tandem.alarm (patch n) t :=
  Tandem.quiet (fun j _ => saved h j)

theorem table_dates :
    [due 0,due 1,due 2,due 3,due 4,due 5]=[175,417,241,241,516,274] := by decide +kernel

theorem remount (n : Nat) :
    let r := restored n
    let s := site (2*n+1)
    decode (unfoldFive (column r s))=singleton true ∧
    ¬Halts CTS.next CTS.halted (singleton true) ∧
    (∀ t i : Nat,run r t (s+↑t+↑i)=run base (11*(2*n+1)+t) (s+↑t+↑i)) := by
  have h := (shape (repaired n)).peek
  rw [stateAt,if_neg (show (2*n+1)%2 ≠ 0 by omega)] at h
  exact ⟨h,fun ⟨j,l⟩ => never 1 j l,merged n⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
