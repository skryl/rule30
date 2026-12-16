import Rule30.CompassPeriod

/-! Backward recovery of period-101 stock. Two established
predecessor cells suffice to recover the entire half-row to
their west. Only six short subwords need exhaustive checking. -/
namespace Rule30.Rotor.Front.Pair.Compass.SixRecovery
open Center.Reverse
open Ruler
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

def Clear (x : Row) (t : Nat) (a : Int) :=
  ∀j<a,frame x t j=stock t j

def Lock (p : Int) (d : Nat) :=
  ∀ e : Fin 4,∀ r : Fin 2,
    (Center.Reverse.invert (Center.Reverse.word bit (p-d-2) (d+2)) e.val (d+2)).testBit r.val=bit (p-d-13+r.val)

theorem table : Lock 2 4 ∧ Lock 88 3 ∧ Lock 74 8 ∧
    Lock 55 5 ∧ Lock 39 9 ∧ Lock 19 6 := by
  unfold Lock
  decide +kernel

variable {x : Row} {t d : Nat} {a p : Int}

private theorem eqWord (x y : Row) (j l : Int) (n : Nat)
    (h : ∀ k : Nat,k<n → x (j+k)=y (l+k)) : Center.Reverse.word x j n=Center.Reverse.word y l n := by
  induction n generalizing j l with
  | zero => rfl
  | succ n ih =>
    have e : x j=y l := by simpa using h 0 (by omega)
    rw [Center.Reverse.word,Center.Reverse.word,e,ih (j+1) (l+1)]
    intro k hk
    rw [show j+1+↑k=j+↑(k+1:Nat) by omega,show l+1+↑k=l+↑(k+1:Nat) by omega]
    exact h _ (by omega)

private theorem previous (h : Clear x (t+1) a) {j : Int} (l : j<a)
    (u : frame x t (j+1)=stock t (j+1)) (v : frame x t (j+2)=stock t (j+2)) :
    frame x t j=stock t j := by
  have z := h j l
  rw [Ruler.add,frame,run,run,Rule30.step,Int.natCast_one,Int.add_sub_cancel,
    show j+1+1=j+2 by omega,stock.next,localRule,u,v,Bool.xor_left_inj] at z
  exact z

theorem pull (h : Clear x (t+1) a) (e : (95+a+11*↑(t+1:Nat))%101=p)
    (w : Lock p d) : Clear x t (a-d) := by
  let j := a-d-2
  have z : Center.Reverse.word (Rule30.step (frame x t)) (j+1) (d+2)=Center.Reverse.word bit (p-d-2) (d+2) := by
    apply eqWord
    intro k u
    have v := h (j+k) (by unfold j;omega)
    rw [Ruler.add,frame,run,run,Int.natCast_one,show j+↑k+1=j+1+↑k by omega,stock] at v
    rw [v]
    apply bit.same
    unfold j
    omega
  have pair (r : Fin 2) : frame x t (j+r.val)=stock t (j+r.val) := by
    have f := w ⟨Center.Reverse.word (frame x t) (j+↑(d+2:Nat)) 2,short _ _ _⟩ r
    rw [←z,invert_ok,Center.word_bit _ _ (show r.val<d+2+2 by omega)] at f
    rw [f,stock]
    apply bit.same
    unfold j
    omega
  have both (n : Nat) : frame x t (j-n)=stock t (j-n) ∧ frame x t (j-n+1)=stock t (j-n+1) := by
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero]
      exact ⟨by simpa using pair 0,pair 1⟩
    | succ n ih =>
      have q := previous h (j:=j-↑(n+1:Nat)) (by unfold j;omega)
        (by rw [show j-↑(n+1:Nat)+1=j-↑n by omega];exact ih.1)
        (by rw [show j-↑(n+1:Nat)+2=j-↑n+1 by omega];exact ih.2)
      exact ⟨q,by rw [show j-↑(n+1:Nat)+1=j-↑n by omega];exact ih.1⟩
  intro i l
  have q := (both (j+1-i).toNat).2
  rwa [show j-↑(j+1-i).toNat+1=i by unfold j;omega] at q

end Rule30.Rotor.Front.Pair.Compass.SixRecovery
