import Rule30.ForwardLoomTollBoard

/-! One encoder on raw tapes. The entire patch geometry is
shared by all choices of masks and flag at a given depth. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Rotor.Front.Pair.Compass (bit)
open Sieve (depth oneField otherField flag pick)

theorem pick_size (n : Nat) (w : Bits) : (pick n w).length=n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pick,List.length_cons,ih]

theorem inputs (w : Bits) : Sieve.Fits (depth w) (oneField (depth w) w) (otherField (depth w) w) := by
  unfold Sieve.Fits oneField otherField
  rw [List.length_map,pick_size,pick_size];exact ⟨rfl,rfl⟩

def compile (w : Bits) := physical (inputs w) (flag w)
def code := Sieve.fixed compile (fun w => span (depth w))

variable {d : Nat} {u v : Bits} (h : Sieve.Fits d u v) (b : Bool)

private theorem equal {d k : Nat} {u v x y : Bits} {a b : Bool}
    (h : Sieve.Fits d u v) (g : Sieve.Fits k x y)
    (e : d=k) (f : u=x) (r : v=y) (l : a=b) : physical h a=physical g b := by
  subst k x y b
  rfl

theorem prepared : compile (Sieve.raw d u v b)=physical h b := by
  have z := Sieve.recovered h b
  apply equal _ h z _ _ (Sieve.flagAt _)
  · rw [z,(Sieve.masks h b).1]
  rw [z,(Sieve.masks h b).2]

theorem exterior (i : Int) (l : i<0) :
    physical h b i=Oak.left.read (0-i-1).toNat := by
  rw [Oak.left_read]
  exact ((plan h b).left i l).trans (bit.same (by omega))

theorem right (i : Int) (l : ↑(span d)≤i) : physical h b i=false := by
  apply (plan h b).blank Sieve.room (Sieve.space d u v b)
  rw [atStart]
  unfold span at l
  omega

private theorem pack (f : Bits → Row) (sizes : Bits → Nat) (w : Bits) (n : Nat)
    (x : Row) (e : sizes w=n) (p : f w=x) (a : ∀ i<0,x i=Oak.left.read (0-i-1).toNat)
    (r : ∀ i : Int,↑n≤i → x i=false) : (Sieve.fixed f sizes).row w=x := by
  funext i
  rw [Encoding.row]
  simp only [Sieve.fixed,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,e,p]
  split
  · exact (a _ (by assumption)).symm
  split
  · rw [show (↑(i-0).toNat:Int)=i by omega]
  rw [r _ (by omega)]
  simp [Period.read]

theorem installed : code.row (Sieve.raw d u v b)=physical h b :=
  pack compile (fun w => span (depth w)) _ _ _ (congrArg span (Sieve.recovered h b))
    (prepared h b) (exterior h b) (right h b)

include h in
theorem geometry : (code.data (Sieve.raw d u v b)).length=span d := by
  simp only [code,Sieve.fixed,List.length_ofFn,Sieve.recovered h]

end Rule30.ForwardLoom.Toll
