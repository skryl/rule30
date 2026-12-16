import Rule30.PentaTollSwiftBootEastUnique
import Rule30.Front

/-! The eastern memory is lossless on finite perturbations.
For finite words on the blank exterior it never repeats exactly,
regardless of how often the first contact coincides. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Attach
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {y : Row} {d : Nat}

theorem Closed.distinguish (h : Closed y d) {u v : East} (e : u≠v)
    (k : Nat) (g : ∀i,k≤i → u i=v i) (n : Nat) :
    iterate y d u n≠iterate y d v n := by
  have a : board y false u≠board y false v := by
    intro f
    exact e ((extract y false u).symm.trans ((congrArg east f).trans (extract y false v)))
  have b : ∀i : Int,i>220+↑k → board y false u i=board y false v i := by
    intro i l
    rw [board,board,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact g _ (by omega)
  intro eq
  apply run_ne_of_bounded a b (d*n)
  rw [h.orbit,h.orbit,eq]

def blank : Row := fun _ => false

theorem empty (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

set_option exponentiation.threshold 512 in
theorem center (y : Row) (u : East) : board y false u 208=true := by
  rw [board,if_neg (by decide),if_pos (by decide)]
  decide +kernel

theorem bound (y : Row) (b : Bool) (w : List Bool) :
    ∃r : Int,208≤r ∧ ∀t : Nat,Rightmost (run (board y false (input b w)) t) blank (r+↑t) := by
  let x := board y false (input b w)
  have z : x 208=true := center y _
  have u : ∀i : Int,i>220+↑w.length → x i=blank i := by
    intro i l
    rw [show x=board y false (input b w) from rfl,board,if_neg (by omega),if_neg (by omega),
      input,List.getElem?_eq_none (by simp;omega)]
    rfl
  obtain ⟨r,h⟩ := exists_rightmost (x:=x) (y:=blank) (by
    intro e
    rw [e] at z
    exact Bool.false_ne_true z) u
  have l : ¬r<208 := by
    intro e
    exact Bool.false_ne_true ((h.2 208 e).symm.trans z)
  refine ⟨r,by omega,?_⟩
  intro t
  simpa only [empty] using h.after t

theorem Closed.never (h : Closed y d) (l : 0<d) (b : Bool) (w : List Bool)
    (j k : Nat) (u : j<k) : iterate y d (input b w) j≠iterate y d (input b w) k := by
  obtain ⟨r,_,a⟩ := bound y b w
  have m := a (d*j)
  have n := a (d*k)
  intro e
  rw [h.orbit,e] at m
  rw [h.orbit] at n
  have v := m.unique n
  have := Nat.mul_lt_mul_of_pos_left u l
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Attach
