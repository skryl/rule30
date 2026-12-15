import Rule30.CompassBellHeadsPace

/-!
The rightmost failure of the upper spatial period stays on ray 6
at every tick. It is a local origin for heads constrained to its
right. A head and one sign bit can retain an unbounded signed
counter through any number of ordinary diagonal time steps.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open HeadPilot (q live seed)
open Ruler (frame)

def zero (x : Row) (i : Int) := x i ^^ x (i+143)

theorem rightmost (t : Nat) : zero (frame seed t) 6=true := by
  induction t with
  | zero => rw [Ruler.origin];decide +kernel
  | succ t ih =>
    rw [zero,HeadPilot.tick,HeadPilot.tick,
      show (6:Int)+143+1=6+1+143 by decide,show (6:Int)+143+2=6+2+143 by decide,
      HeadPilot.ends _ (6+1) (by decide),HeadPilot.ends _ (6+2) (by decide)]
    have a : ∀ l m b c : Bool, (l ^^ m)=true →
        (localRule l b c ^^ localRule m b c)=true := by decide
    exact a _ _ _ _ ih

theorem marker (t : Nat) (i : Int) (a : 6≤i) :
    zero (frame seed t) i=decide (i=6) := by
  by_cases e : i=6
  · subst i;exact rightmost t
  rw [zero,HeadPilot.ends _ _ (by omega),decide_eq_false e,Bool.xor_self]

theorem here (s : Nat) {i : Int} (a : 6≤i) :
    zero (live s) i=decide (i=6) := marker _ _ a

inductive Clear (x : Row) : Int → Int → Prop
  | halt {i} : zero x i=true → Clear x i i
  | left {i j} : zero x i=false → Clear x (i-1) j → Clear x i j

theorem clear (s : Nat) {i j : Int} (a : 6≤i) : Clear (live s) i j ↔ j=6 := by
  by_cases e : i=6
  · subst i
    have k : zero (live s) 6=true := here s a
    constructor
    · intro h
      cases h with
      | halt => rfl
      | left f _ => simp [k] at f
    rintro rfl;exact .halt k
  have k : zero (live s) i=false := by rw [here s a,decide_eq_false e]
  have r := clear s (i:=i-1) (j:=j) (by omega)
  constructor
  · intro g
    cases g with
    | halt f => simp [k] at f
    | left _ h => exact r.mp h
  exact fun h => .left k (r.mpr h)
termination_by (i-6).toNat
decreasing_by omega

structure Pointer where
  ray : Int
  negative : Bool

/-- The value is solely a proof annotation for the head and the sign bit. -/
def place (n : Int) : Pointer := ⟨6+↑n.natAbs,decide (n<0)⟩

def change (x : Row) (down : Bool) (p : Pointer) : Pointer :=
  let negative := if zero x p.ray then down else p.negative
  let pos := if negative=down then p.ray+1 else p.ray-1
  ⟨pos,negative && !zero x pos⟩

theorem atZero (t : Nat) (n : Int) :
    zero (frame seed t) (place n).ray=decide (n=0) := by
  dsimp only [place]
  rw [marker _ _ (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem unitStep (t : Nat) (down : Bool) (n : Int) :
    change (frame seed t) down (place n)=place (if down then n-1 else n+1) := by
  rw [change,atZero]
  dsimp only [place]
  cases down <;> by_cases h : n=0 <;> by_cases g : n<0 <;>
    simp [h,g] <;> try omega
  all_goals try rw [marker _ _ (by omega)]
  all_goals try simp [Bool.eq_iff_iff]
  all_goals try omega
  all_goals
    constructor
    · omega
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
