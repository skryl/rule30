import Rule30.TagRelayApexBridgeFaultCounter

/-! Exact retry schedule for the all-open decrement/increment loop. The two bursts may have arbitrary independent lengths. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Sixteen.Switch (Table)
namespace Bridge.Fault.Dual
open Repeater (Mask)
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble} {F : Nat → Table}


open Repeater (Feed Mask Active Script Start tape play permit source installed position phase pending here queue hit)
open Repeater.Clear (live Fair burst allOpen)
open HiddenTile.Ivy.Fifo (line)
open Beacon.Long (program)
variable {f : Feed} {m : Mask} {r : Active} {s : Script}

def hits (p q : Nat) : Mask := fun n => decide (13+p≤n ∧ n<13+p+q)

variable (g : Start x (play allOpen) (permit allOpen) 0)
include g

theorem present (a : Mask) (p n : Nat) :
    (Repeater.flag (trial x a (burst p) (L*n+662))=true ↔ 13+p≤n) := by
  rw [(data g _ _ _).2.1]
  have h : queue (play allOpen) 0 n=[] ↔ 13≤n := Repeater.halts _
  rw [h]
  cases n with
  | zero => simp
  | succ n =>
    have h : permit allOpen (n+1)=true := rfl
    simp only [live,h,burst,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

theorem emitted (a : Mask) (p n : Nat) :
    Rule30.Packet.Has (generated x a (burst p) n) (-877) 4
      (if 13+p≤n then 6 else 0) := by
  have h := sent g a (burst p) n
  have w := ((data g a (burst p) n).2.1).symm.trans (present g a p n)
  simpa only [w] using h

theorem strict (p q : Nat) (dense : Bool) (t : Nat) :
    Loss.Detect.test Beacon.Long.count dense false (trial x (hits p q) (burst p)) t ↔
      ∃n,t=L*n+2109 ∧ 13+p+q≤n := by
  rw [intact g]
  apply exists_congr
  intro n
  rw [←(data g (hits p q) (burst p) n).2.1,present g,hits,decide_eq_false_iff_not]
  omega

theorem tolerant (a : Mask) (p : Nat) (dense : Bool) (t : Nat) :
    Loss.Detect.report Beacon.Long.count dense (trial x a (burst p)) t ↔
      ∃n,t=L*n+2104 ∧ 13+p≤n := by
  rw [counter g]
  apply exists_congr
  intro n
  rw [←(data g a (burst p) n).2.1,present g]

theorem first (p q : Nat) (dense : Bool) :
    let v := trial x (hits p q) (burst p)
    (Loss.Detect.report Beacon.Long.count dense v (L*(13+p)+2104) ∧
      ∀t,t<L*(13+p)+2104 → ¬Loss.Detect.report Beacon.Long.count dense v t) ∧
    (Loss.Detect.test Beacon.Long.count dense false v (L*(13+p+q)+2109) ∧
      ∀t,t<L*(13+p+q)+2109 → ¬Loss.Detect.test Beacon.Long.count dense false v t) := by
  refine ⟨⟨(tolerant g _ _ _ _).mpr ⟨_,rfl,Nat.le_refl _⟩,?_⟩,
    ⟨(strict g _ _ _ _).mpr ⟨_,rfl,Nat.le_refl _⟩,?_⟩⟩
  · intro t l u
    obtain ⟨n,rfl,h⟩ := (tolerant g _ _ _ _).mp u
    unfold L Repeater.length at l
    omega
  intro t l u
  obtain ⟨n,rfl,h⟩ := (strict g _ _ _ _).mp u
  unfold L Repeater.length at l
  omega

omit g in
theorem silent (w : Start x (play allOpen) (permit allOpen) r)
    (l : 1≤r.val ∧ r.val≤11) (a b : Mask) (dense : Bool) (t : Nat) :
    ¬Loss.Detect.report Beacon.Long.count dense (trial x a b) t := by
  rw [counter w]
  rintro ⟨k,_,u,_⟩
  exact Repeater.healthy _ l _ u

end Bridge.Fault.Dual


end Rule30.TagRelay.Apex
