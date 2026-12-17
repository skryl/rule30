import Rule30.GridProductSteer
import Rule30.TransitTimeBits

/-!
A response involving two generated cells and fresh literals.
The Pascal recurrence in Transit.Integrals allows an independent
column for each initial variable. Here intervening cells can be
arbitrary functions of earlier inputs, because the two upper
arguments are assigned inside the orbit. Only first arrivals and
cancellation of their initial four-way response are needed.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Ruler (frame)
open Transit.Integrals (cube flip pascal)

abbrev Family := Bool → Bool → Digits → Row

def response (f : Family) (n : Nat) (i : Int) (w : Digits) : Bool :=
  mixed (frame (f false false w) n) (frame (f true false w) n)
    (frame (f false true w) n) (frame (f true true w) n) i

def level (s : Nat) : Int := -(↑(2*s):Int)

structure Inputs (f : Family) (k : Nat) : Prop where
  pair : ∀ w,Square (f false false w) (f true false w) (f false true w) (f true true w) 2
  cancel : ∀ w i,i≤0 → mixed (f false false w) (f true false w)
      (f false true w) (f true true w) i=false
  fresh : ∀ a b w s,Rightmost (f a b w) (f a b (flip w (k+2*s+1))) (level (s+1)+1)

theorem gap {x y : Row} {i : Int} (h : Rightmost x y (i+1)) (n : Nat) :
    (frame x (n+1) i ^^ frame y (n+1) i)=
      (frame x n i ^^ frame y n i ^^ !frame x n (i+2)) := by
  have d := Ruler.front h n
  rw [HiddenTile.advance,HiddenTile.advance,←d.2 (i+2) (by omega)]
  exact (show ∀ a b c d e : Bool,c≠d →
    (localRule a c e ^^ localRule b d e)=(a ^^ b ^^ !e) by decide) _ _ _ _ _ d.1

theorem collect (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Row) (i : Int) :
    (mixed x₀ x₁ x₂ x₃ i ^^ mixed y₀ y₁ y₂ y₃ i)=
      ((x₀ i ^^ y₀ i) ^^ (x₁ i ^^ y₁ i) ^^ (x₂ i ^^ y₂ i) ^^ (x₃ i ^^ y₃ i)) := by
  exact (show ∀ a b c d e f g h : Bool,
    (a ^^ b ^^ c ^^ d ^^ (e ^^ f ^^ g ^^ h))=
      ((a ^^ e) ^^ (b ^^ f) ^^ (c ^^ g) ^^ (d ^^ h)) by decide) _ _ _ _ _ _ _ _

theorem cancelSigns (a b c d e f g h : Bool) :
    (a ^^ !e ^^ (b ^^ !f) ^^ (c ^^ !g) ^^ (d ^^ !h))=
      (a ^^ b ^^ c ^^ d ^^ (e ^^ f ^^ g ^^ h)) := by
  exact (show ∀ a b c d e f g h : Bool,
    (a ^^ !e ^^ (b ^^ !f) ^^ (c ^^ !g) ^^ (d ^^ !h))=
      (a ^^ b ^^ c ^^ d ^^ (e ^^ f ^^ g ^^ h)) by decide) _ _ _ _ _ _ _ _

theorem derivative {f : Family} {k : Nat} (h : Inputs f k) (s n : Nat) (w : Digits) :
    let i := level (s+1)
    let v := flip w (k+2*s+1)
    (response f (n+1) i w ^^ response f (n+1) i v)=
      (response f n i w ^^ response f n i v ^^ response f n (level s) w) := by
  dsimp only
  unfold response
  rw [collect,collect,gap (h.fresh false false w s),gap (h.fresh true false w s),
    gap (h.fresh false true w s),gap (h.fresh true true w s),
    show level (s+1)+2=level s by unfold level;omega,cancelSigns]
  rfl

def full (f : Family) (k s n : Nat) (w : Digits) :=
  cube k s (response f n (level s)) w

theorem base {f : Family} {k : Nat} (h : Inputs f k) (n : Nat) (w : Digits) :
    full f k 0 n w=pascal 1 n := by
  have e := product (h.pair w) (h.cancel w _ (by decide)) n
  rw [show (2:Int)+↑n-2=level 0+↑n by unfold level;omega] at e
  rw [show 1=2^(0:Nat) by decide,Transit.Integrals.binary,Nat.testBit_zero]
  exact e

theorem initial_zero {f : Family} {k : Nat} (h : Inputs f k) (s : Nat) (w : Digits) :
    full f k s 0 w=false := by
  have g : response f 0 (level s)=fun _ => false := by
    funext u
    simp only [response,Ruler.origin]
    exact h.cancel u _ (by unfold level;omega)
  rw [full,g,Transit.Integrals.cube_zero]

theorem step_full {f : Family} {k : Nat} (h : Inputs f k) (s n : Nat) (w : Digits) :
    full f k (s+1) (n+1) w=(full f k (s+1) n w ^^ full f k s n w) := by
  unfold full
  rw [cube,cube,←Transit.Integrals.cube_xor]
  apply congrArg (fun g => cube k s g w)
  funext u
  exact derivative h s n u

theorem signature {f : Family} {k : Nat} (h : Inputs f k) (s n : Nat) (w : Digits) :
    full f k s n w=pascal (s+1) n := by
  induction n generalizing s with
  | zero => rw [initial_zero h,pascal]
  | succ n ih =>
    cases s with
    | zero => exact base h _ _
    | succ s => rw [step_full h,ih,ih,pascal]

end Rule30.Grid.Product
