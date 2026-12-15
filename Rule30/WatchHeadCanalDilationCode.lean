import Rule30.WatchHeadCanalDilationParse

/-! For a fixed number of flags, one finite-interval encoding
works at every scale. Its western background and blank tail
are independent of the input. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Tide (radius)
open Tide.Beat (encode)
open Pivot (domain inferN)
set_option maxRecDepth 4500

def boundary (n b : Nat) := Bars.boundary n (5*b)+↑(Bars.contact n (base b))
def widthAt (n b : Nat) := (boundary n b-site 0).toNat
def install (n b : Nat) (v : Bits) := physical n (read b v) (gridAt n b v)
def code (b : Nat) := Tide.Beat.stack
  (fun L => widthAt (inferN (L-56*(5*b))) b) (fun L => install (inferN (L-56*(5*b))) b)

private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Tide.Beat.stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

private theorem blankUpper {x : Row} {b : Int} (p : ∀i≥b,x i=false) (t : Nat) :
    ∀i≥b+↑t,run x t i=false := by
  induction t with
  | zero => exact fun i h => p i (by omega)
  | succ t ih =>
    intro i h
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

variable (n : Nat) (xs w : Bits)

theorem blankAt (i : Int) (h : boundary n xs.length≤i) : physical n xs w i=false := by
  rw [physical,origin]
  apply blankUpper (Bars.blank n (base xs.length) w)
  have u := headTime n xs
  rw [(baseCount _).1]
  unfold boundary at h;omega

variable (p : domain n w)
include p

theorem installed : (code xs.length).row (raw xs w)=physical n xs w := by
  have v := Pivot.recovery n (Pivot.fitted n p)
  rw [Pivot.fitted n p] at v
  rw [code,embedded,length n xs w p,extent,Bars.extent,Nat.add_sub_cancel_left,v]
  refine assemble (boundary n xs.length) (install n xs.length) _ _ ?_ (armed n xs w).1 (blankAt n xs w)
  rw [install,(recover n xs w p).1,(recover n xs w p).2]

end Rule30.SparseTag.Square.Dilation
