import Rule30.QueueDialOrbitRecord

/-! Two bits suffice. The first distinguishes the high command from
the low or empty command. The second identifies fresh flashes at
all positive ages, including those between commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Kite (flash past)
local notation "root" => Beacon.code.row []

def fresh (x : Row) (a : Nat) : Nat → Bool
  | 0 => false
  | m+1 => if flash x a m then !past x a m else fresh x a m

def sample (x : Row) (a m : Nat) : Bool × Bool :=
  (Kite.wire x a m==some 0,fresh x a m)

def packet (x : Row) (a : Nat) := sample x a (2*(4*a+1))

theorem colored (a i k : Nat) (g : a=2^i*(2*k+1)) (m : Nat) (h : 2*a+Kite.depth i<m) :
    fresh root a m=decide (k=0) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fresh]
    by_cases e : m=2*a+Kite.depth i
    · subst m;rw [if_pos ((emitted a i k _ g).mpr rfl),newRay a i k g]
    rw [if_neg (fun f => e ((emitted a i k _ g).mp f))]
    exact ih (by omega)

theorem packets (a i k : Nat) (g : a=2^i*(2*k+1)) :
    packet root a=(decide (i%3=0),decide (k=0)) := by
  have l : 2^i≤a := by
    rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  have y : 2*a+Kite.depth i<2*(4*a+1) := by have := Kite.upper i;omega
  have e : Kite.age [] a=a := by simp [Kite.age,Kite.half,body]
  have f : Kite.lead [] a=2*a := by simp [Kite.lead,Beacon.delay]
  have z := Kite.received [] a i k (2*(4*a+1)) (e.trans g)
    (fun j h => Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) l) (by omega)
  rw [packet,sample,z,colored a i k g _ y]
  by_cases h : i%3=0 <;> simp [h]

def record (x : Row) (a : Nat) := (packet x a).2=true

theorem records (a : Nat) (p : 0<a) :
    record root a ↔ ∃i,a=2^i := by
  rw [record]
  constructor
  · obtain ⟨i,k,g⟩ := Ruler.decompose a p
    rw [packets a i k g,decide_eq_true_eq]
    rintro rfl;exact ⟨i,by simpa using g⟩
  rintro ⟨i,rfl⟩
  rw [packets _ i 0 (by simp)];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
