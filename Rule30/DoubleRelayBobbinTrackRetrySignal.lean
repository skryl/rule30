import Rule30.DoubleRelayBobbinTrackRetryRoute

/-! Exact and persistent readings. The command index and the raw
sample dates can both be taken arbitrarily late. Any single erase
per three-channel read is allowed, including at earlier contacts.
The separate one-cell alarm can be skipped on any set of commands
whose complement is cofinal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def alarmDelay (q : Queue.Panel) (j k : Nat) := delay q j + 2^(j+3)*k

theorem alarm_later (q : Queue.Panel) (j k : Nat) (w : Word) :
    q.after (q.deck j w) (alarmDelay q j k) (q.tap (j+2))=true ↔ w=[] := by
  rw [alarmDelay,Nat.pow_succ 2 (j+2),Nat.mul_assoc,Queue.Panel.deck,q.clock,←Nat.add_assoc,
    q.stride,decide_eq_false (by omega : ¬(2*k)%2=1),Bool.xor_false,←q.clock]
  exact sample ..

theorem alarm_long (q : Queue.Panel) (j k : Nat) : k<q.P*alarmDelay q j k := by
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (q.e.positive q.i))
  have h := Nat.le_mul_of_pos_left k (Nat.two_pow_pos (j+3))
  have z := delay_pos q j
  rw [alarmDelay]
  omega

def alarm (d : Nat) (x : Row) (n t k : Nat) :=
  let q := Queue.board d x
  Ruler.frame x (t+q.P*alarmDelay q (3*n) k) (q.tap (3*n+2))

def pulse (s : Schedule) (size d : Nat) (x : Row) (n k : Nat) :=
  ∃t,Route s size d x n t ∧ alarm d x n t k=true

def outcome (s : Schedule) (size d : Nat) (x : Row) (n : Nat) (b : Option Bool) :=
  ∃t,Route s size d x n t ∧ choose s d n (Ruler.frame x t)=b

variable (s : Schedule) (p : CTS.Program) (w : Word) (n : Nat)

local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "C" => CTS.initial p w
local notation "Q" => Queue.panel p

theorem result (b : Option Bool) :
    outcome s p.size D X n b ↔ (tape p w n).head?=b := by
  simp only [outcome,route,exists_eq_left,arrival,chooses]

theorem at_opening (k : Nat) :
    alarm D X n (elapsed p w n) k=true ↔ CTS.halted (iterateSource CTS.next C n) := by
  rw [alarm,(Queue.fixedClock (Queue.ready p w)).1,Ruler.add,arrival,Queue.install]
  exact alarm_later ..

theorem signal (k : Nat) :
    pulse s p.size D X n k ↔ CTS.halted (iterateSource CTS.next C n) := by
  simp only [pulse,route,exists_eq_left,at_opening]

theorem same (k : Nat) :
    pulse s p.size D X n k ↔ outcome s p.size D X n none := by
  rw [signal,result]
  exact (List.head?_eq_none_iff).symm

theorem persists (h : CTS.halted (iterateSource CTS.next C n))
    (m : Nat) (e : n≤m) (k : Nat) : pulse s p.size D X m k := by
  rw [signal]
  have l := remaining C h m
  rw [Nat.sub_eq_zero_of_le e] at l
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)

theorem permanent :
    (∃i,∀m,i≤m → ∀k,pulse s p.size D X m k) ↔ Halts CTS.next CTS.halted C := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(signal ..).mp (h i (Nat.le_refl _) 0)⟩
  rintro ⟨i,h⟩
  exact ⟨i,persists s p w i h⟩

theorem cofinal (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ pulse s p.size D X m (rounds m)) ↔
    Halts CTS.next CTS.halted C := by
  constructor
  · rintro ⟨m,_,_,e⟩
    exact ⟨m,(signal ..).mp e⟩
  rintro ⟨i,h⟩
  obtain ⟨m,l,e⟩ := live (max i cut)
  exact ⟨m,by omega,e,persists s p w i h m (by omega) _⟩

theorem raw_dates {t : Nat} (h : Route s p.size D X n t) (k : Nat) :
    n≤t ∧ t+k<t+(Q).P*alarmDelay Q (3*n) k ∧
    (run X (t+(Q).P*alarmDelay Q (3*n) k)
        ((Q).tap (3*n+2)+↑(t+(Q).P*alarmDelay Q (3*n) k))=true ↔
      CTS.halted (iterateSource CTS.next C n)) := by
  rw [route] at h
  subst t
  refine ⟨(timing p w n).1,Nat.add_lt_add_left (alarm_long ..) _,?_⟩
  have h := at_opening p w n k
  rw [alarm,(Queue.fixedClock (Queue.ready p w)).1] at h
  exact h

end Rule30.DoubleRelay.Bobbin.Track.Retry
