import Rule30.PentaTollSwiftRepeatInput
import Rule30.PentaTollSwiftRepeatRun

/-! The preload really is present in the edited film at the stated
coordinates, as are the three taps. The westward copies of these
samples are the exact missing physical operations. -/
namespace Rule30.Penta.Toll.Swift.Port
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem east (x : Row) (b : Bool) (t : Nat) (i : Int) (l : 8+↑(138730+t:Nat)≤i) :
    run (write x b) t i=run x (138730+t) i := by
  rw [run_add]
  have a : ∀j : Int,221≤j → write x b j=run x 138730 j :=
    fun j h => if_neg (by omega)
  have z := Ruler.same a t (i-t) (by omega)
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at z

theorem nextEast (x : Row) (c : Rule) (b : Bool) (i : Int) (l : 8+↑length≤i) :
    next x c b i=run x length i := by
  rw [next]
  split
  · exact east _ _ 344 i l
  rfl

theorem slotEast (x : Row) (c : Rule) (b : Bool) (t : Nat) (i : Int) (l : 8+↑t≤i) :
    slot x c b t i=run x t i := by
  rw [slot]
  split
  · rename_i h
    rw [east _ _ _ _ (by omega),Nat.add_sub_of_le h.2]
  rfl

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream}

theorem Runs.same (h : Runs p d v f) (j : Nat) :
    ∀i : Int,8+↑(length*j:Nat)≤i → f j i=run (f 0) (length*j) i := by
  induction j with
  | zero => intro i _;rw [Nat.mul_zero,run]
  | succ j ih =>
    intro i l
    rw [Nat.mul_succ] at l ⊢
    rw [h.step,nextEast _ _ _ _ (by omega),run_add]
    have z := Ruler.same ih length (i-length) (by omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at z

theorem Runs.east (h : Runs p d v f) (t : Nat) (i : Int) (l : 8+↑t≤i) :
    film p d v f t i=run (f 0) t i := by
  have a := Nat.div_add_mod t length
  have z := Ruler.same (h.same (t/length)) (t%length) (i-↑(t%length:Nat)) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,←run_add,a] at z
  rw [film,slotEast _ _ _ _ _ (by omega)]
  exact z

theorem Runs.input (h : Runs p d v f) (j : Nat) (l : 0<j) :
    sample (f 0) j=film p d v f (69534*j-63) (69540*(j:Int)-61) := by
  rw [h.east _ _ (by omega),readAt _ _ l]

theorem feeds (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (k : Nat) :
    lamps f k=film p d v f (length*(k/3)+offset (k%3)) (-1) := by
  have l : offset (k%3)<138730 := by unfold offset;split <;> first | decide | split <;> decide
  have a : offset (k%3)<length := by unfold length;omega
  rw [film,Nat.mul_add_div (by unfold length;decide),Nat.div_eq_of_lt a,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt a,slot,if_neg (by omega)]
  rfl

end Rule30.Penta.Toll.Swift.Port
