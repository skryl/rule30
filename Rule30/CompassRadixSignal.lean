import Rule30.CompassRadixRestore

/-!
The continuation bit on an active address is one physical reading
at the existing peer tap. On a reserved address the observer always
continues. Neither the digit length nor a target is supplied.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (index)
open Ruler (frame)

abbrev Panel := Sweep.Panel

namespace Panel
variable (q : Panel)

def span (n v : Nat) := q.P*(Chime.phase v-Chime.phase n)
def go (w : Nat) (x : Row) (j : Nat) := !active w j || q.peer x j

theorem future {w n v : Nat} (h : moves w n v) : Chime.phase n<Chime.phase v := by
  have u := strict h
  have := Chime.monotone (Nat.le_of_lt u)
  omega

theorem done {w n v : Nat} (h : moves w n v) :
    frame (q.row n) (q.span n v)=q.row v :=
  q.continuous (Nat.le_of_lt (future h))

theorem outside {n k : Nat} (h : k=index n) :
    q.span n (write n k)=q.last k := by
  rw [span,finish h,Chime.simple h,Nat.add_sub_cancel_left];rfl

theorem inside {w n j k : Nat} (h : j=index n) (g : terminal w n k) (p : j<k) :
    q.span n (write n k)=q.delay j+q.span (n+2^j) (write (n+2^j) k)+q.delay j := by
  have v := future (show moves w (n+2^j) (write (n+2^j) k) from ⟨k,promote h g p,rfl⟩)
  rw [span,span,Sweep.Panel.delay,restore h p,Sweep.back (divisible h p),←Nat.mul_add,←Nat.mul_add]
  rw [Chime.twice h] at v ⊢
  apply congrArg (fun d => q.P*d)
  omega

theorem bound {w n j k : Nat} (h : j=index n) (g : terminal w n k) :
    q.last j≤q.span n (write n k) := by
  have u := begins g
  by_cases p : j=k
  · rw [p,q.outside (p ▸ h)];exact Nat.le_refl _
  rw [q.inside h g (by omega)]
  have := (q.fastBound j).2
  omega

theorem signal {w n j k : Nat} (h : j=index n) (g : terminal w n k) :
    q.go w (q.row n) j=decide (j<k) := by
  rw [go,q.operand h,Gray.state,Gray.separated]
  have u := begins g
  by_cases e : j=k
  · rw [e,g.1.2.1,g.1.2.2];simp
  have p : j<k := by omega
  have z := g.2 j p
  rw [decide_eq_true p]
  cases f : active w j <;> cases d : (Gray.gray n).testBit (j+1) <;> try rfl
  exact False.elim (z ⟨Sweep.zero h,f,d⟩)


theorem stage {w n j k : Nat} (h : j=index n) (g : terminal w n k) :
    let x := q.row n
    let y := q.load x j
    let z := q.result x j
    q.actionTime j<q.sample j 1 ∧ q.sample j 1<q.span n (write n k) ∧
      y (q.selector j)=true ∧ z=(!y (q.receiver j)) ∧
      (y (q.receiver j) ^^ q.bias j)=(Gray.gray n).testBit j ∧
      (z ^^ q.bias j)=(!(Gray.gray n).testBit j) ∧
      q.peer x j=(Gray.gray n).testBit (j+1) ∧ q.go w x j=decide (j<k) := by
  obtain ⟨_,_,a,b,c,d,e,_⟩ := Sweep.Panel.stage q h
  rw [Gray.state,Gray.separated] at c d e
  exact ⟨Nat.lt_trans (q.window j).1 (q.window j).2.1,
    Nat.lt_of_lt_of_le (q.window j).2.2 (q.bound h g),a,b,c,d,e,q.signal h g⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Radix
