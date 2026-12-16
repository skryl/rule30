import Rule30.PentaTollEastStrikeGridFifoSerialMaskGrid

/-! A high at the eastern end of an alternating interval protects
it against all inputs from the right. Encoding both Weave letters
as alternating domains therefore fixes the bulk of each long run.
Only the boundary and the adjacent cells can change. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 730

def alt (j : Int) := decide (j%2=0)
def Band (x : Row) (a b : Int) := ∀j,a≤j → j≤b → x j=alt j

theorem stable {x : Row} {a b : Int} (h : Band x a b) (r : b%2=0) (t : Nat) :
    Band (run x t) (a+t) b := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro j l u
    rw [run,Rule30.step,ih (j-1) (by omega) (by omega),ih j (by omega) u]
    by_cases d : j%2=0
    · rw [alt,alt,decide_eq_true d,decide_eq_false (show ¬(j-1)%2=0 by omega)]
      rfl
    rw [ih (j+1) (by omega) (by omega),alt,alt,alt,decide_eq_false d,
      decide_eq_true (show (j-1)%2=0 by omega),decide_eq_true (show (j+1)%2=0 by omega)]
    rfl

def region (n : Nat) := Edge.copies (block false) n++[true]
theorem regionSize (n : Nat) : (region n).length=16*n+1 := by
  rw [region,List.length_append,Edge.size,blockSize,List.length_cons,List.length_nil,Nat.mul_comm]

theorem pixel (n i : Nat) (l : i<(region n).length) :
    (region n)[i]=alt i := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by rw [regionSize] at l;omega
    subst i
    rfl
  | succ n ih =>
    have z : region (n+1)=block false++region n := by
      rw [region,Edge.copies,List.append_assoc,region]
    generalize e : region (n+1)=w at *
    rw [z] at e
    subst w
    by_cases u : i<(block false).length
    · have v : ∀z : Fin 16,(block false)[z.val]?.getD false=alt z.val := by decide +kernel
      have y := v ⟨i,by rw [blockSize] at u;exact u⟩
      rw [List.getElem?_eq_getElem u] at y
      rw [List.getElem_append_left u]
      exact y
    rw [List.getElem_append_right (by omega),ih,blockSize,alt,alt]
    rw [blockSize] at u
    rw [show (↑(i-16:Nat):Int)%2=i%2 by omega]

theorem interval {x : Row} {a : Int} {n : Nat} (h : Window.Slice x a (region n))
    (e : a%2=0) : Band x a (a+16*↑n) := by
  intro j l u
  have v : (j-a).toNat<(region n).length := by rw [regionSize];omega
  have z := h _ v
  rw [pixel n _ v,show (↑(j-a).toNat:Int)=j-a by omega,show a+(j-a)=j by omega,alt,
    show (j-a)%2=j%2 by omega] at z
  exact z

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
