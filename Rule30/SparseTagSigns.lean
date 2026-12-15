import Rule30.SparseTagSplit
import Rule30.CompassBellReflectRoute

/-!
Represent a sum by a list of plus and minus signs, never by its
total. To handle the wraparound, route two copies of the final
fragment and a phase-dependent unit through the initial fragment.
Each token contributes a literal and changes at most a parity bit.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def value (xs : Bits) : Int := (xs.count true:Int)-xs.count false

theorem add (xs ys : Bits) : value (xs++ys)=value xs+value ys := by
  simp only [value,List.count_append]
  omega

theorem neg (xs : Bits) : value (xs.map (!·))= -value xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [show (b::bs).map (!·)=[!b]++bs.map (!·) from rfl,
        show b::bs=[b]++bs from rfl,add,add,ih]
    cases b <;> simp [value] <;> omega

def guide (x u : Bits) : Bits :=
  let (b,ys) := route x
  (if b then u.map (!·) else u)++ys

theorem guiding (x u : Bits) : value (guide x u)=x.foldl put (value u) := by
  let p : Amounts := (u.count true,u.count false)
  have h := fold_signed x p
  rw [show delta p=value u from rfl] at h
  rw [←h]
  dsimp only [p]
  rw [fold_route]
  unfold guide
  dsimp only
  rw [add]
  cases e : (route x).1 <;> simp only [Bool.false_eq_true,if_false,if_true,neg] <;> simp only [value,delta] <;> omega


theorem score (x : Bits) : value (routed x)=rank x := by
  rw [←difference,routing]
  rfl

def turn (low : Bool) : Int := if low then -1 else 0
def wrap (low : Bool) (x y : Bits) :=
  guide x ((if low then [true] else [])++routed y++routed y)

theorem closing (low : Bool) (x y : Bits) :
    value (wrap low x y)=joint (turn low) x y := by
  rw [wrap,guiding,add,add,score,affine x _ (turn low),joint]
  have e : value (if low then [true] else [])+rank y+rank y-turn low =
      2*(rank y-turn low/2) := by
    cases low <;> simp [value,turn] <;> omega
  rw [e]

def fields (low : Bool) : Records × Bits → Records
  | ([],_) => []
  | (x::xs,y) => wrap low x y :: xs.map routed

def balanced (rs : Records) := ∀ x∈rs, value x=0

theorem grouped (low : Bool) (p : Records × Bits) :
    balanced (fields low p) ↔ quiet (turn low) p := by
  rcases p with ⟨_ | ⟨x,xs⟩,y⟩
  · simp [fields,balanced,quiet]
  simp only [balanced,fields,List.forall_mem_cons,List.forall_mem_map,score,closing,
    quiet,zero]
  exact and_comm

end Rule30.SparseTag
