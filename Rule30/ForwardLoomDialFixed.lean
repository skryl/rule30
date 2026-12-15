import Rule30.ForwardLoomDialFamily

/-! A single reader with initial age zero handles both the base
row and the diagnostic row. Within the retained precision it
reads the complete tape at the altered launch. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch formula)

private theorem translates (x : Row) (a : Int) (t : Nat) (z : Int) :
    Ruler.frame (fun i => x (i+a)) t z=Ruler.frame x t (z+a) := by
  have h (i : Int) : run (fun k => x (k+a)) t i=run x t (i+a) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [run,run,step,step,ih,ih,ih]
      congr 2 <;> omega
  rw [Ruler.frame,Ruler.frame,h];congr 1;omega

variable (n e u : Nat)

def sampleAt (x : Row) (u : Nat) := view n (Ruler.frame x ((ref n).P*u))

theorem seen (z : Int) (h : (ref n).tap (address n+1)≤z) :
    sampleAt n (start n e) u z=(ref n).row (e+u) z := by
  have l : (station n).ray≤z-(station n).shift := by
    rw [ref,ForwardLoom.Lens.tap] at h
    rw [Balance.Station.shift]
    change (station n).ray≤z-((Lens.panel n).tap (address n+1)-(station n).ray)
    omega
  have g : ∀i≥(station n).ray,start n e i=
      (fun z => (ref n).row e (z+(station n).shift)) i := visible n e
  rw [sampleAt,view,Ruler.same g _ _ l,translates,Int.sub_add_cancel,Clock.add]

theorem reads (j : Nat) (w : Bits) (l : precision j w≤address n+1) :
    (ref n).parse (sampleAt n (start n e) u) j w=true ↔
    (e+u)%2^(precision j w)=launch j w%2^(precision j w) := by
  let c := ref n
  have a := c.test (e+u) (launch j w) (precision j w)
  rw [show c.E=0 from rfl,Nat.zero_add] at a
  rw [←a,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro h
  rw [seen]
  rcases Nat.lt_or_eq_of_le l with v|v
  · exact Int.le_trans (Int.le_of_lt ((ref n).decreasing v)) (Int.le_of_lt h)
  rw [←v];exact Int.le_of_lt h

theorem leading {j : Nat} {v : Bits} (h : e+u=launch j v)
    (k : Nat) (w : Bits) (l : precision k w≤address n+1) :
    (ref n).parse (sampleAt n (start n e) u) k w=true ↔ k=j ∧ w=v := by
  rw [reads n e u k w l,←show (ref n).E+(e+u)=e+u from Nat.zero_add _,←Clock.test]
  exact (ref n).parsed (n:=e+u) (by rw [show (ref n).E=0 from rfl,Nat.zero_add,h]) _ _

theorem lagged {i : Nat} {v : Bits} (h : i≤index n)
    (d : (atStep n i).tape=true::v) (k : Nat) (w : Bits) (l : precision k w≤address n+1) :
    (ref n).parse (sampleAt n (variant n i) (ageAt n i)) k w=true ↔ k=3*i ∧ w=false::v := by
  have a := date n h
  rw [d] at a
  change entry n+ageAt n i=launch (3*i) (true::v) at a
  have f : launch (3*i) (true::v)=launch (3*i) (false::v)+2^(defects i) := by
    rw [formula,formula,defects,Nat.pow_succ,←Nat.mul_add]
    apply congrArg (fun b => 2^(3*i)*b)
    simp [Rotor.Front.Pair.Compass.Queue.body,Bool.toNat]
    omega
  have r : defects i≤address n+4 := by unfold defects address;omega
  have b : entry n+lag n (defects i)+ageAt n i=
      launch (3*i) (false::v)+2^(address n+4) := by
    have g := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) r
    unfold lag
    omega
  obtain ⟨t,c⟩ := Nat.pow_dvd_pow 2 (by omega : precision k w≤address n+4)
  rw [variant,reads n _ _ k w l,b,c,Nat.add_mul_mod_self_left]
  have g := leading n (launch (3*i) (false::v)) 0 rfl k w l
  rw [reads n _ _ k w l,Nat.add_zero] at g
  exact g

end Rule30.SparseTag.Ratio.Dial
