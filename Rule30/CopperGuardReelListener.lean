import Rule30.CopperGuardReelSender

/-! A seven-state read-only listener. A state records the next
tick modulo three and the last bit of column 2, or is permanently
closed. Only the first 00 pair can produce an output. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

namespace Listener

abbrev State := Option (Fin 3 × Bool)

def next : State → Bool → State
  | none,_ => none
  | some (p,r),z => if r || z then some (⟨(p.val+1)%3,by omega⟩,z) else none

def accept : State → Bool → Bool
  | none,_ => false
  | some (p,r),z => !(r || z) && decide (p.val≠2)

/-- State after consuming the bit at tick t. Initialization treats
the imaginary predecessor of tick zero as high. -/
def scan (x : Row) : Nat → State
  | 0 => next (some (0,true)) (run x 0 2)
  | t+1 => next (scan x t) (run x (t+1) 2)

def hit (x : Row) (t : Nat) := accept (scan x t) (run x (t+1) 2)=true
def alarm (x : Row) := ∃t,hit x t

variable {x : Row} {t i : Nat}

theorem tracking (v : ∀i<t,¬Column.pair x i) :
    scan x t=some (⟨(t+1)%3,by omega⟩,run x t 2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have y : (run x t 2 || run x (t+1) 2)=true := by
      have f := v t (by omega)
      unfold Column.pair at f
      cases r : run x t 2 <;> cases z : run x (t+1) 2 <;> simp_all
    rw [scan,ih (fun i l => v i (by omega)),next,if_pos y]
    congr 3
    simp only
    omega

theorem output (v : ∀i<t,¬Column.pair x i) :
    hit x t ↔ Column.pair x t ∧ (t+1)%3≠2 := by
  rw [hit,tracking v,accept]
  simp [Column.pair]

theorem closed (h : Column.initialPair x t) (q : t<i) : scan x i=none := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le (show t≤i by omega) with rfl|v
    · rw [scan,tracking h.2,next,h.1.1,h.1.2];rfl
    rw [scan,ih v,next]

theorem pulse (h : Column.initialPair x t) :
    hit x i ↔ i=t ∧ (t+1)%3≠2 := by
  rcases Nat.lt_trichotomy i t with l|rfl|l
  · rw [output (fun j u => h.2 j (by omega))]
    simp [h.2 i l,show i≠t by omega]
  · rw [output h.2]
    simp [h.1]
  rw [hit,closed h l,accept]
  simp [show i≠t by omega]

theorem detects (h : Column.initialPair x t) : alarm x ↔ (t+1)%3≠2 := by
  unfold alarm
  simp only [pulse h,exists_eq_left]

end Listener

end Rule30.Copper.GuardReel
