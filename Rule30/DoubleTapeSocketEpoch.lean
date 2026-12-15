import Rule30.DoubleTapeSocketTrain
import Rule30.DoubleTapeRepeat

/-! The complete active part of the moving board returns on an
explicit clock. Every countdown and commanded write repeats. The
rays below this part count the completed epochs with unbounded
precision, even when sampled at the raw zero pulse itself. These
new digits drive controlled-NOTs at every depth, forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
open Transit.Front (Rays sample find)
set_option Elab.async false

def span (r : Nat → Int) (k n : Nat) :=
  (rightCell 201 (Direction.count n)+1-anchor r k).toNat+1

def epoch (r : Nat → Int) (k n : Nat) := 1111*2^span r k n

def elapsed (x : Row) (period : Nat) (q : Nat → Int) (u width : Nat) (z : Row) :=
  find x period q 0 u (fun d => z (q d)) width

variable {p u v : Bool} {r q : Nat → Int} {x y : Row} {k n b t : Nat}

theorem count (g : Rays x t q) (m u width : Nat) :
    elapsed x t q u width (frame x (t*m+u))=m%2^width := by
  apply Rays.unique g (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro d hd
  have periodic := Rays.periodic g 0 u (m%2^width) width (m/2^width) d hd
  rw [Nat.mod_add_div] at periodic
  simpa [sample,Nat.add_comm u] using periodic.symm

theorem clocks (g : Rays x t q) (even : t%2=0) (d : Nat) :
    ∃ δ<t*2^d, ∀ m, Pulse x (q d) (t*2^d) (t*2^d*m+δ) :=
  recurring (by rw [Nat.mul_mod,even];simp) (g d)

theorem Generator.delay (g : Generator p u v r) (k n : Nat) :
    129280*n+5922<epoch r k n ∧ epoch r k n%2=0 := by
  have lt := g.low k
  have h := Nat.lt_two_pow_self (n:=span r k n)
  have hi : 116352*n+5320<span r k n := by
    unfold span anchor rightCell Direction.count
    omega
  constructor
  · unfold epoch;omega
  rw [epoch,span,Nat.pow_succ]
  omega

theorem Generator.reset (g : Generator p u v r)
    (e : Variant y (board p u v r k n b) (r k)) :
    Returns y (anchor r k) (epoch r k n) ∧
      ∃ q, Rays y (epoch r k n) q ∧ ∀ d, q d<anchor r k := by
  obtain ⟨live,_,tail⟩ := g.installed e
  obtain ⟨s,h,hi⟩ := live.rays tail
  have top : Returns y (rightCell 201 (Direction.count n)+1) 1111 := by
    intro i hi
    exact tail 1 i (by omega)
  have ret : Returns y (anchor r k) (epoch r k n) := by
    intro i lo
    exact top.deep (span r k n) i (by unfold span;omega)
  let q := fun d => s (span r k n+d)
  have digits : Rays y (epoch r k n) q := by
    intro d
    rw [epoch,Nat.mul_assoc,←Nat.pow_add]
    exact h _
  refine ⟨ret,q,digits,?_⟩
  intro d
  apply Int.lt_of_not_ge
  intro lo
  have v := ret.repeatAt (2^d) 0 _ lo
  rw [Nat.add_zero,Ruler.origin] at v
  exact (digits d).1 v

/-- At a common origin the finite upward phase and the downward
geometric count restart. A fresh register counts those restarts
at any fixed phase. The physical stationary gate also starts a
new evaluation. No intervention is used between epochs. -/
theorem Generator.epochs (g : Generator p u v r)
    (e : Variant y (board p u v r k n b) (r k)) :
    let t := epoch r k n
    ∃ c q, (c=b ∨ c=b+2^k) ∧ Rays y t q ∧ (∀ d, q d<anchor r k) ∧
      (∀ d, ∃ δ<t*2^d, ∀ m, Pulse y (q d) (t*2^d) (t*2^d*m+δ)) ∧
      ∀ m, Rhythm.Core (run y (t*m)) (anchor r k) ∧
        Command (frame y (t*m)) p u v r k n c ∧
        (∀ u j, anchor r k≤j → frame y (t*m+u) j=frame y u j) ∧
        ∀ u w, elapsed y t q u w (frame y (t*m+u))=m%2^w := by
  obtain ⟨live,_,_⟩ := g.installed e
  obtain ⟨ret,q,h,hi⟩ := g.reset e
  obtain ⟨c,hc,high⟩ := g.controlled e
  refine ⟨c,q,hc,h,hi,clocks h (g.delay k n).2,?_⟩
  intro m
  refine ⟨?_,g.commandOf ?_,ret.repeatAt m,count h m⟩
  · rw [epoch,show 1111=11*101 by decide,Nat.mul_assoc,Nat.mul_assoc]
    exact live.hold _
  intro i lo
  have eq := ret.repeatAt m 0 i (by unfold anchor;omega)
  rw [Nat.add_zero,Ruler.origin] at eq
  exact eq.trans (high i lo)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
