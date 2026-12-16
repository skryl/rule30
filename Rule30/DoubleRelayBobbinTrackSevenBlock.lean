import Rule30.TrackChimePin
import Rule30.DoubleRelayBobbinTrackSevenWatch

/-! Only the subslot for the current live checkpoint can matter.
Only slots 0, 1 and 2 carry data. The fourth closes the block. -/
namespace Rule30.TrackChime.Seven
open Trio (State encode bit closed)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1300000

def selected (x : Row) (n : Nat) :=
  choose (reg x (4*n)) (bit x (4*n)) (bit x (4*n+1)) (bit x (4*n+2))

def scan (u : Nat → Bool) : Nat → State
  | 0 => 0
  | n+1 => latch (active n) (scan u n) (u n)

def repeated (x : Row) (u : Nat → Bool) :=
  ∀n j,j<3 → Gate.asked x (4*n+j) → bit x (4*n+j)=u n

def agrees (x : Row) (u : Nat → Bool) :=
  ∀n,high (active n) (reg x (4*n))≠reg x (4*n) → selected x n=u n

variable {x : Row} {u : Nat → Bool} {n m : Nat}

theorem truthful (x : Row) : agrees x (selected x) := fun _ _ => rfl

theorem within (n j : Nat) (l : j<4) :
    reg x (4*n+j+1)=turn (active n) j (reg x (4*n+j)) (bit x (4*n+j)) := by
  rw [reg]
  unfold mode focus turn driver pin
  rw [show (4*n+j)/4=n by omega,show (4*n+j)%4=j%4 by omega]

theorem requested (g : Armed x) (m : Nat) :
    Gate.asked x m ↔ encode (focus m) (reg x m)=5 :=
  Gate.enabled (loaded g m)

private theorem feed (p : Bool) (s : State) (a b c v : Bool)
    (f : encode (pin p 0) s=5 → a=v)
    (k : encode (pin p 1) (turn p 0 s a)=5 → b=v)
    (l : encode (pin p 2) (turn p 1 (turn p 0 s a) b)=5 → c=v)
    (e : high p s≠s) : choose s a b c=v := by decide +revert +kernel

theorem enough (g : Armed x) (v : repeated x u) : agrees x u := by
  intro n e
  have h (j : Nat) (l : j<3) :
      encode (pin (active n) j) (reg x (4*n+j))=5 → bit x (4*n+j)=u n := by
    have z : focus (4*n+j)=pin (active n) j := by
      unfold focus pin
      rw [show (4*n+j)/4=n by omega,show (4*n+j)%4=j%4 by omega]
    rw [←z,←requested g]
    exact v n j l
  have q := h 1 (by decide)
  have r := h 2 (by decide)
  rw [within n 1 (by decide)] at r
  rw [within n 0 (by decide)] at q r
  exact feed _ _ _ _ _ _ (h 0 (by decide)) q r e

theorem block (x : Row) (n : Nat) :
    reg x (4*(n+1))=latch (active n) (reg x (4*n)) (selected x n) := by
  rw [Nat.mul_succ,within n 3 (by decide),within n 2 (by decide),
    within n 1 (by decide),within n 0 (by decide)]
  exact cycle _ _ _ _ _ _

theorem commute (a : agrees x u) (n : Nat) : reg x (4*n)=scan u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,scan,←ih]
    by_cases e : high (active n) (reg x (4*n))=reg x (4*n)
    · simp [latch,e]
    rw [a n e]

theorem holds (e : reg x m=3) (l : m≤n) : reg x n=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,reg,ih (by omega),closed]

theorem retry (g : Armed x) (a : agrees x u) (e : scan u n=3)
    (l : 4*n≤m) (dense : Bool) : test count dense x (1048576*m+15163) := by
  rw [sensor g]
  exact ⟨_,rfl,holds ((commute a n).trans e) l⟩

theorem report (g : Armed x) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan u n=3 := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨m,_,p⟩ := (sensor g _ _).mp v
    exact ⟨m,(commute a m).symm.trans (holds p (by omega))⟩
  rintro ⟨n,e⟩
  exact ⟨_,retry g a e (Nat.le_refl _) dense⟩

end Rule30.TrackChime.Seven
