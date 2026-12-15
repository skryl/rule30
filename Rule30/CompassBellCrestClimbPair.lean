import Rule30.CompassBellCrestClimbNext

/-!
Keep the two nonnegative parts of each signed coordinate
separate throughout installation. A digit of each operand
drives an independent input of a physical comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Dial (Stream Quiet)

abbrev Operand := Nat × Nat
def plain (u : Word) : Operand := (u.count true,u.count false)
def joint (p : Bool) (a b : Word) : Operand :=
  (5*a.count true+p.toNat+2*b.count true,5*a.count false+2*b.count false)

def amounts (p : Bool) : Body → List Operand
  | .plain _ => []
  | .series a xs b => joint p a b :: xs.map plain

def record (w : Word) := amounts (upper (start w)) (parse (line w))
def digits (d : Nat) (x : Operand) := (x.1.testBit d,x.2.testBit d)
def comparisons (xs : List Operand) (d : Nat) : Stream := (false,false)::xs.map (digits d)
def balance (x : Operand) (d : Nat) : Int := (↑(x.1/2^d):Int)-↑(x.2/2^d)
def value (d : Nat) (x : Operand) : Int := 5^d*balance x d
def values (xs : List Operand) (d : Nat) := xs.map (value d)

theorem size (xs : List Operand) (d : Nat) :
    (comparisons xs d).length=1+xs.length := by
  rw [comparisons,List.length_cons,List.length_map,Nat.add_comm]

theorem starts (p : Bool) (u : Body) :
    values (amounts p u) 0=scores p u := by
  have j (a b : Word) : value 0 (joint p a b)=exterior p a b := by
    simp [value,balance,joint,exterior,Rise.weight];omega
  have q : value 0 ∘ plain=Rise.weight := by
    funext w
    simp [value,balance,plain,Rise.weight]
  cases u with
  | plain _ => rfl
  | series a xs b => rw [amounts,values,List.map_cons,j,List.map_map,q];rfl

theorem equal (x : Operand) (d : Nat) :
    (digits d x).1=(digits d x).2 ↔ value d x%2=0 := by
  rw [value,Rise.remains]
  simp only [digits,Nat.testBit_to_div_mod,balance]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem quiet (xs : List Operand) (d : Nat) :
    Quiet (comparisons xs d) ↔ Even (values xs d) := by
  induction xs with
  | nil => simp [Quiet,comparisons,Even,values]
  | cons x xs ih =>
    have a : Quiet (comparisons (x::xs) d) ↔
        (digits d x).1=(digits d x).2 ∧ Quiet (comparisons xs d) := by
      simp [Quiet,comparisons]
    rw [a,ih,equal,values,values,List.map_cons,evenCons]

theorem half (d : Nat) (x : Operand) (h : value d x%2=0) :
    value (d+1) x=update (value d x) := by
  rw [value,Rise.remains] at h
  have b : balance x d=2*balance x (d+1) := by
    rw [balance] at h
    rw [balance,balance,Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    omega
  rw [update,value,value,b,Int.pow_succ',Int.mul_assoc,
    Int.mul_left_comm ((5:Int)^d) 2]
  omega

theorem later (xs : List Operand) (d : Nat) (h : Even (values xs d)) :
    (values xs d).map update=values xs (d+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [values,List.map_cons,evenCons] at h
    change _::(values xs d).map update=_::values xs (d+1)
    rw [ih h.2,half _ _ h.1]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
