import Rule30.ClockLimitCrossing
import Rule30.ClockAlarmTail

/-!
The closing half-line is prepared against the fixed background
clock alone. Its only job is to prevent a late pulse from setting
the detector. The clock has 34 phases regardless of the input size.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave (pair Block Loaded state duration tip)
open Ruler (frame)
open HiddenTile (Strip)
open Quad.Glider.Courier (Below paste pull pull_low pull_high)
open ClockSelector (checker odd)
open ClockAlarm (Port Rim)

def drive (p : Nat) : Row := fun i => (pair p).testBit i.toNat

def back (p : Nat) : Nat → Row
  | 0 => checker 0 1
  | n+1 => pull (drive p) (back (p+1) n) 0

variable {x : Row} {p n : Nat}

theorem beyond (p n : Nat) :
    Below (back p n) (checker 0 (1+n)) (-5*↑n) := by
  induction n generalizing p with
  | zero => intro i _;rfl
  | succ n ih =>
    have u : Below (frame (back p (n+1)) 1) (checker 0 (1+n)) (-5*↑n) := by
      intro i hi
      rw [back,pull_low _ _ _ _ (by omega)]
      exact ih _ i hi
    have f := ClockAlarm.prior_checker u
    rw [show 1+n+1=1+(n+1) by omega, show -5*↑n-5=(-5:Int)*↑(n+1:Nat) by omega] at f
    exact f

theorem close (hold : Below x (back p n) 0)
    (idle : ∀ t<n, Strip (frame x t) 0 2 (pair (p+t))) :
    Below (frame x n) (checker 0 1) 0 := by
  induction n generalizing x p with
  | zero => rw [Ruler.origin];exact hold
  | succ n ih =>
    have a := idle 0 (by omega)
    rw [Ruler.origin,Nat.add_zero] at a
    have s : Port x 0 = Port (pull (drive p) (back (p+1) n) 0) 0 := by
      have u : x 0=(pair p).testBit 0 := a 0 (by decide)
      have v : x 1=(pair p).testBit 1 := a 1 (by decide)
      rw [Port,Port,pull_high _ _ _ _ (by omega),pull_high _ _ _ _ (by omega),Int.zero_add,u,v]
      rfl
    have q := ClockAlarm.next_low hold s
    have z : Below (frame x 1) (back (p+1) n) 0 := by
      intro i hi
      rw [q i hi,back,pull_low _ _ _ _ hi]
    rw [Nat.add_comm n 1,Ruler.add]
    apply ih z
    intro t ht
    rw [←Ruler.add,show p+1+t=p+(1+t) by omega]
    exact idle _ (by omega)

theorem fasten (hold : Below x (back p n) 0)
    (idle : ∀ t≤n, Strip (frame x t) 0 2 (pair (p+t)))
    (phase : (p+n)%34=2) :
    Rim (run x n) ↑n := by
  have z := close hold fun t ht => idle t (by omega)
  intro k
  by_cases e : k=0
  · subst k
    have f := idle n (Nat.le_refl n) 0 (by decide)
    rw [frame,pair,phase] at f
    rw [Int.natCast_zero,Int.sub_zero]
    simpa only [Int.natCast_zero,Int.add_zero,Int.zero_add] using f
  have f := z (-(k:Int)) (by omega)
  rw [frame,show -(k:Int)+↑n=↑n-↑k by omega,checker,odd] at f
  rw [f]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem shut {i : Int} (h : Rim x i) (t : Nat) : ¬Mark (run x t) i := by
  have g : Rim (run x t) i := by
    induction t with
    | zero => exact h
    | succ t ih => exact ih.next
  intro z
  have f := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,← Int.sub_zero i,← Int.natCast_zero,g] at f
  contradiction

end Rule30.ClockLimit
