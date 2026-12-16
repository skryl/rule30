import Rule30.CompassQueueFlareResendEdit

/-! An open gate cannot close before the next data low.
There is no duration bound or upper tail condition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Port (Rest doubleLow firstDouble)

-- Seven columns beginning at a+5. Both choices of the upper
-- neighbor are checked at every tick.
def mask : Nat → Nat
  | 0 => 0x4000000000000000400000000
  | 1 => 0x400000000000000040000000000000
  | 2 => 0x800000000000000080000
  | 3 => 0x10000000100000001000000000000000
  | 4 => 0x400000000000000040
  | 5 => 0x400000004000000000000000400
  | 6 => 0x4000000040000000000040004000000
  | 7 => 0x400000004000000040000000400
  | 8 => 0x8000800080000000000080008000000
  | 9 => 0x200000002000000020000000200
  | 10 => 0x40004000400000000000400040000000
  | 11 => 0x4000000040000000400000004
  | _ => 0

private theorem steps : ∀ k : Fin 11,
    Fixed 7 (403+39*↑k.val) (mask k.val) (mask (k.val+1)) := by decide +kernel

private theorem finish : ∀ u : Fin 128,(mask 11).testBit u.val=true →
    u.val.testBit 4=false := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem enter : ∀ v : Fin 2048,(Port.hold 9).testBit v.val=true →
    v.val.testBit 4=false → v.val.testBit 5=true →
    (mask 0).testBit (v.val%128)=true := by decide +kernel

variable {x : Row} {a : Int} {j k n : Nat}

def opened (x : Row) (a : Int) (j : Nat) :=
  run x (11*j+9) (a+9)=false

def data (x : Row) (a : Int) (j : Nat) :=
  run x (11*j+9) (a+10)=false

theorem persists (h : Rest x a) (e : ∀ i≤j,¬doubleLow x a i)
    (g : opened x a j) : opened x a (j+1) := by
  have u := Port.resting (j:=j) h (h.quiet.mpr (fun i l => e i (by omega)))
  have q := u.mid 9 (by decide)
  let y := run x (11*j+9)
  have v : Band y (a+5) 403 11 (Port.hold 9) := by unfold y;rw [run_add];exact q
  have z := enter ⟨word y (a+5) 11,short ..⟩ v.2
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),
    show a+5+↑(4:Nat)=a+9 by omega,show a+5+↑(5:Nat)=a+10 by omega,
    Port.shrink y (a+5) 11 7 (by decide)] at z
  have d : y (a+10)=true :=
    by cases p : y (a+10) with
    | true => rfl
    | false => exact False.elim (e j (by omega) ⟨g,p⟩)
  have r (i : Nat) (hi : i≤11) : Band (run y i) (a+5) (403+39*↑i) 7 (mask i) := by
    induction i with
    | zero => exact ⟨v.1,z g d⟩
    | succ i ih =>
      have b := (ih (by omega)).next (fixed (by decide) (steps ⟨i,by omega⟩))
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show (403:Int)+39*↑i+39=403+39*↑(i+1:Nat) by omega] at b
      exact b
  have f := finish ⟨word (run y 11) (a+5) 7,short ..⟩ (r 11 (by decide)).2
  dsimp only at f
  rw [word_bit _ _ (by decide),show a+5+↑(4:Nat)=a+9 by omega] at f
  rw [opened,show 11*(j+1)+9=11*j+9+11 by omega,run_add]
  exact f

theorem stays (h : Rest x a) (g : opened x a j) (l : j≤k)
    (e : ∀ i<k,¬doubleLow x a i) : opened x a k := by
  induction l with
  | refl => exact g
  | step _ ih => exact persists h (fun i v => e i (by omega)) (ih (fun i v => e i (by omega)))

theorem guaranteed (h : Rest x a) (g : opened x a j)
    (e : ∀ i<j,¬doubleLow x a i) (l : j≤k) (d : data x a k)
    (p : ∀ i,j≤i → i<k → ¬data x a i) : firstDouble x a k := by
  have q : ∀ i<k,¬doubleLow x a i := by
    intro i hi r
    by_cases b : i<j
    · exact e i b r
    exact p i (by omega) hi r.2
  exact ⟨⟨stays h g l q,d⟩,q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
