import Rule30.TransitSenseSplit

/-!
A greedy receiver compiler. Given any nonzero linear test of the
chosen source difference, it produces a single physical output
passing that test. The patch is selected before execution.
-/
namespace Rule30.Transit.Sense
open Arithmetic (Tape)
open Time (Line)
open Ruler (frame)

def compile (L : Line → Bool) (u : Bank) (a : Int) (j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | d+1 =>
    let b := !L (column (push u a false) (a-2) (j+1))
    setFirst b (compile L (push u a b) (a-2) (j+1) d)

variable {L : Line → Bool} {u : Bank} {a : Int} {j : Nat}

theorem compile.keep (linear : ∀ f g, L (Time.sum f g)=(L f ^^ L g))
    (yes : L (column u a j)=true) (d : Nat) :
    L (column (load u a (compile L u a j d) d) (a-↑(2*d)) (j+d))=true := by
  induction d generalizing u a j with
  | zero =>
    have e : column (load u a (compile L u a j 0) 0) a j = column u a j := by
      funext k
      have q : signal (load u a (compile L u a j 0) 0 k) a = signal (u k) a := by
        funext t
        exact Ruler.same (a:=a) (fun i hi => by simp [load,hi]) t a (Int.le_refl _)
      rw [column,column,q]
    simpa only [Nat.mul_zero,Int.ofNat_zero,Int.sub_zero,Nat.add_zero,e] using yes
  | succ d ih =>
    let b := !L (column (push u a false) (a-2) (j+1))
    have child : L (column (push u a b) (a-2) (j+1))=true := by
      rw [branches,linear] at yes
      unfold b
      cases e : L (column (push u a false) (a-2) (j+1)) with
      | true => exact e
      | false => simpa [e] using yes
    rw [compile,load_push,show a-↑(2*(d+1))=a-2-↑(2*d) by omega,
      show j+(d+1)=j+1+d by omega]
    exact ih child

theorem compile.output {x : Row} {n d : Nat} (pos : 0<d) (eq : d+(j+1)=2^n)
    (linear : ∀ f g, L (Time.sum f g)=(L f ^^ L g))
    (yes : L (Time.diff (Time.change (signal x a)) j)=true) :
    L (Sense.output x a d (compile L (frame x) a j d) false (2^n))=true := by
  rw [← original] at yes
  have e := keep linear yes d
  rw [load_patch] at e
  let y := compile L (frame x) a j d
  have fin : column (patch x a d y false) (a-↑(2*d)) (j+d) =
      Sense.output x a d y false (2^n) := by
    funext k
    have z : signal (patch x a d y false k) (a-↑(2*d)) 0=false := by
      rw [signal,Ruler.origin,patch,if_neg (show ¬a≤a-↑(2*d) by omega),
        if_neg (Int.lt_irrefl _)]
      simp
    rw [column,show j+d+1=2^n by omega,Time.frobenius,z,Nat.zero_add,Bool.xor_false]
    rfl
  exact fin ▸ e

end Rule30.Transit.Sense
