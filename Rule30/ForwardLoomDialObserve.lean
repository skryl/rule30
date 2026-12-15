import Rule30.ForwardLoomDialErase

/-! The same zero-age reference sees the complete initial word
on the true input and on every diagnostic row. A phase shift
invisible at this precision carries the defect. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (n : Nat)

def view (x : Row) : Row := fun z => x (z-(station n).shift)

theorem parse (e : Nat) (w : Bits) (l : w.length≤size n) :
    (ref n).parse (view n (start n e)) 0 w=true ↔
      e%2^(precision 0 w)=launch 0 w%2^(precision 0 w) := by
  let c := ref n
  have d : precision 0 w≤address n+1 := by unfold precision address index size at *;omega
  have a := c.test e (launch 0 w) (precision 0 w)
  rw [show c.E=0 from rfl,Nat.zero_add] at a
  rw [←a,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro h
  have p : (ref n).tap (address n+1)≤z := by
    rcases Nat.lt_or_eq_of_le d with v|v
    · exact Int.le_trans (Int.le_of_lt ((ref n).decreasing v)) (Int.le_of_lt h)
    rw [←v];exact Int.le_of_lt h
  have g : (station n).ray≤z-(station n).shift := by
    rw [ref,ForwardLoom.Lens.tap] at p
    rw [Balance.Station.shift]
    change (station n).ray≤z-((Lens.panel n).tap (address n+1)-(station n).ray)
    omega
  rw [view,visible n e _ g,Int.sub_add_cancel]

theorem original (u w : Bits) (l : w.length≤size n) :
    (ref n).parse (view n (start n (launch 0 u))) 0 w=true ↔ u=w := by
  rw [parse n _ _ l]
  exact Rotor.Front.Pair.Compass.Queue.Fast.comparison ..

theorem variantParse {i : Nat} (h : size n<i) (u : i≤index n) (w : Bits) (l : w.length≤size n) :
    (ref n).parse (view n (variant n i)) 0 w=true ↔ raw n true=w := by
  have d : precision 0 w≤defects i := by unfold precision defects;omega
  obtain ⟨s,g⟩ := Nat.pow_dvd_pow 2 d
  obtain ⟨r,t,_⟩ := resolve n (by unfold defects address;omega : defects i≤address n+1)
  rw [variant,parse n _ _ l,t,g,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact Rotor.Front.Pair.Compass.Queue.Fast.comparison ..

end Rule30.SparseTag.Ratio.Dial
