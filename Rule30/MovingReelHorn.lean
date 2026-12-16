import Rule30.MovingReelSieveGain

/-!
A first high can generate the marker directly from the undisturbed
background. Test the finite eastern cone driven by each pulse and
transfer the result to the unbounded Rule 30 row.
-/
namespace Rule30.MovingReel.Horn
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding cell
open Cancel.Feedback.Cascade (Low)
open Center.Reverse (word)
open Center (driven)
open Gauge (base Shield)
open Sieve (Slot site cell pair push west east ticks Tip Ready)

def upper (s : Slot) : Nat → Nat
  | 0 => word Cancel.Feedback.wall 6 108
  | t+1 => driven (upper s t) ((west s).testBit t) % 2^(108-(t+1))

def good (s : Slot) : Nat → Bool
  | 0 => true
  | t+1 => good s t && ((west s).testBit t || ((upper s t).testBit 0 == (east s).testBit t))

def Pure (z : Row) := ∀j≥(6:Int),z j=base j
def Rows (z y : Row) (s : Slot) (t : Nat) :=
  (∀i,z (site i)=cell s y i t) ∧ word z 6 (108-t)=upper s t

set_option maxRecDepth 4000
set_option maxHeartbeats 1700000

private theorem chart (s : Slot) : good s (ticks s)=true := by
  cases s <;> decide +revert +kernel

private theorem post (i : Fin 4) : (Cancel.limit 6).testBit (upper (some i) 99)=true := by
  decide +revert +kernel

variable {s : Slot} {z y : Row} {t u : Nat}

theorem fits (h : t<u) (p : good s u=true) :
    (west s).testBit t=true ∨ (upper s t).testBit 0=(east s).testBit t := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at p
    by_cases l : t=u
    · subst t;exact p.2
    exact ih (by omega) p.1

theorem Rows.next (p : Rows z y s t) (h : t<ticks s) : Rows (step z) y s (t+1) := by
  have b : ticks s≤99 := by cases s <;> simp [ticks]
  have m := fits h (chart s)
  rw [←p.2,Center.word_bit z 6 (by omega),Int.natCast_zero,Int.add_zero] at m
  constructor
  · intro i
    have g : (cell s y i t || z (site i+1))=
        (cell s y i t || (pair s y i).2.testBit t) := by
      cases i with
      | zero =>
        rw [cell,if_pos h,pair,show site 0+1=6 by decide]
        rcases m with f|f
        · dsimp only;rw [f,Bool.true_or,Bool.true_or]
        rw [f]
      | succ i =>
        rw [show site (i+1)+1=site i by unfold site;omega,p.1,pair]
        dsimp only
        rw [cell,cell,if_pos h,if_pos h,pair]
    rw [step,show site i-1=site (i+1) by unfold site;omega,p.1,p.1,
      localRule,g,Sieve.past i h]
    exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  have f : z 5=(west s).testBit t := by
    rw [←show site 0=5 by decide,p.1,cell,if_pos h,pair]
  rw [show (6:Int)=5+1 by decide,Center.Masks.word_next,
    show 108-(t+1)+1=108-t by omega,show (5:Int)+1=6 by decide,p.2,f,upper]

theorem cold (s : Slot) (y : Row) (l : t≤ticks s) : Rows (run (push s y) t) y s t := by
  induction t with
  | zero =>
    constructor
    · intro i
      rw [run,push,if_pos (by unfold site;omega),show (5-site i).toNat=i by unfold site;omega]
    rw [upper,run]
    apply Center.words_equal
    intro i _
    rw [push,if_neg (by omega),base,periodic,Cancel.Feedback.wall]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem below (s : Slot) (y : Row) : Low (run (push s y) (ticks s)) y := by
  intro j h
  have q := (cold s y (Nat.le_refl _)).1 (5-j).toNat
  rw [cell,if_neg (by omega),show site (5-j).toNat=j by unfold site;omega] at q
  exact q

theorem first (i : Fin 4) (y : Row) : Ready (run (push (some i) y) 99) y := by
  refine ⟨below (some i) y,?_⟩
  have f := (cold (some i) y (t:=99) (Nat.le_refl _)).2
  change word _ 6 9=_ at f
  rw [Shield,Cancel.Feedback.Cascade.Stamp,f]
  exact post i

theorem blank (a : Tip y) (p : Pure y) : run (push none y) 11=y := by
  funext j
  by_cases h : j<6
  · exact below none y _ h
  rw [p _ (by omega),←show run base 11=base from Bloom.short]
  apply light_cone
  intro k l _
  by_cases q : k<6
  · rw [(a.push none) _ (by omega) q,Sieve.bare _ (by omega) q]
  rw [push,if_neg q]

end Rule30.MovingReel.Horn
