import Rule30.CouplerWindowMarker
import Rule30.CopperVeto

/-! A zero travelling west through a long clear corridor cannot
serve directly as the phase-nine low at a waiting station. The
predecessor check uses the five-bit bound at every intermediate row. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
namespace Window

private def old (p u w : Nat) : Bool :=
  decide (min 16 u ≤ depth p (w.testBit 0) (w.testBit 1) (w.testBit 2)
    (w.testBit 3) (w.testBit 4))

private def backwards (p u : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,m,v => [0,1,2,3].any fun z =>
      let a := pull v m z
      (a.testBit 0 == clock (p+k)) &&
        (clock (p+k) || !a.testBit 1) &&
        old (p+k) (u+k) (a >>> 1) &&
        backwards p u k (m+1) (a >>> 1)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem absent : backwards 12 6 10 7 2=false := by decide +kernel

variable {x : Row} {b : Int} {p t u k m v : Nat}

private theorem age (l : Lower x b p) (q : Quiet x b k) (d : u≤bound x b p) :
    min 16 (u+k) ≤ bound (run x k) b (p+k) := by
  induction k with
  | zero => exact Nat.le_trans (Nat.min_le_right ..) d
  | succ k ih =>
    have s : Quiet x b k := fun j h => q j (by omega)
    have r := ih s
    have a := progress (wall l s) (q k (by omega))
    rw [run,←Nat.add_assoc p]
    omega

private theorem valid (r : 5≤m) (w : Has x (b+1) m v)
    (h : min 16 u≤bound x b p) : old p u v=true := by
  rw [old,decide_eq_true_eq,w 0 (by omega),w 1 (by omega),w 2 (by omega),
    w 3 (by omega),w 4 (by omega)]
  simpa [bound,Int.add_assoc] using h

private theorem two_bits (x : Row) (b : Int) :
    ∃ z∈[0,1,2,3], Has x b 2 z := by
  refine ⟨prepend (x b) (x (b+1)).toNat,?_,?_⟩
  · cases x b <;> cases x (b+1) <;> decide
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · rw [Ancestry.low,Int.natCast_zero,Int.add_zero]
  rw [Ancestry.high _ _ 0,Int.natCast_one]
  cases x (b+1) <;> decide

private theorem necessary (l : Lower x b p) (d : u≤bound x b p)
    (q : Quiet x b k) (r : 5≤m) (w : Has (run x k) (b+1) m v) :
    backwards p u k m v=true := by
  induction k generalizing m v with
  | zero => rfl
  | succ k ih =>
    obtain ⟨z,hz,zz⟩ := two_bits (run x k) (b+↑m)
    have a := reconstruct (x:=run x k) (b:=b) w zz
    have s : Quiet x b k := fun i h => q i (by omega)
    have c := (wall l s).current
    have upper : Has (run x k) (b+1) (m+1) (pull v m z >>> 1) := by
      intro i hi
      rw [Nat.testBit_shiftRight,a (1+i) (by omega)]
      congr 1
      omega
    rw [backwards,List.any_eq_true]
    refine ⟨z,hz,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨⟨?_,?_⟩,valid (by omega) upper (age l s d)⟩,ih s (by omega) upper⟩
    · simpa [c] using a 0 (by omega)
    rw [a 1 (by omega),Int.natCast_one,←c]
    have f := q k (by omega)
    rw [hit] at f
    cases e : run x k b <;> cases g : run x k (b+1) <;> simp [e,g] at *

private theorem shape (w : 16≤bound x b 9)
    (z : ∀ i, b+3≤i → i≤b+7 → x i=false) :
    Has x (b+1) 7 2 := by
  have a : ∀ d e : Bool, 16≤depth 9 d e false false false →
      d=false ∧ e=true := by decide +kernel
  rw [bound,z (b+3) (by omega) (by omega),z (b+4) (by omega) (by omega),
    z (b+5) (by omega) (by omega)] at w
  obtain ⟨v,u⟩ := a _ _ w
  intro i hi
  by_cases r : i<2
  · rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,v]
      decide
    rw [Int.natCast_one,show b+1+1=b+2 by omega,u]
    decide
  rw [z _ (by omega) (by omega),show 2=2^1 by decide,Nat.testBit_two_pow]
  simp [show 1≠i by omega,show i≠1 by omega]

theorem gap (l : Lower x b p) (q : Quiet x b t) (e : 16≤t)
    (z : ∀ i, b+3≤i → i≤b+7 → run x t i=false) :
    ¬marker x b t := by
  intro g
  have h := (triple_iff (wall l q)).mp g.1
  have f : 16≤bound (run x t) b 9 := by
    have s := history l q
    rw [Nat.min_eq_left e,bound,depth,h] at s
    exact s
  let n := t-10
  have r : Quiet x b n := fun i u => q i (by unfold n at *; omega)
  have y : Lower (run x n) b 12 := (wall l r).phase (by unfold n; omega)
  have d : 6≤bound (run x n) b 12 := by
    have a := history l r
    rw [bound,depth,show (p+n)%13=12 by unfold n; omega] at a
    exact Nat.le_trans (by unfold n;omega : 6≤min 16 n) a
  have u : Quiet (run x n) b 10 := by
    intro i hi
    rw [←run_add]
    exact q _ (by unfold n; omega)
  have w := shape f z
  have a := necessary (m:=7) (v:=2) y d u (by decide)
    (by rw [←run_add,show n+10=t by unfold n;omega]; exact w)
  exact Bool.false_ne_true (absent.symm.trans a)


open Rotor.Front.Pair.Compass

/-- At a clearance, place the phase-nine input at the west-moving
image of tap j. Before the collision, five untouched zeros exclude
the desired marker independently of lower data. -/
theorem in_flight (a : Queue.Panel) (j k s i : Nat)
    (h : a.touch (Ruler.frame x s) k) (r : 5≤a.distance j)
    (d : 2*i<Copper.depth a j k) (atTap : b+3=a.tap j+↑s-↑i)
    (l : Lower x b p) (q : Quiet x b (s+i)) (e : 16≤s+i) :
    ¬marker x b (s+i) := by
  apply gap l q e
  intro z left right
  have u := ((a.blank ..).mp h.1).2
  have v := (a.geometry j).2.1
  have w := (a.geometry k).2.1
  unfold Copper.depth at d
  have zero : ∀ t y, run (fun _ => false) t y=false := by
    intro t
    induction t with
    | zero => intro y; rfl
    | succ t ih => intro y; simp [run,step,ih,localRule]
  rw [run_add]
  apply Eq.trans _ (zero i z)
  apply light_cone
  intro y lo hi
  have f := u (y-↑s) (by omega) (by omega)
  rw [Ruler.frame,Int.sub_add_cancel] at f
  exact f


end Window
end Rule30.Coupler
