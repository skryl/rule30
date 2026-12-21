import Rule30.GridRevisitMajorityHigherShiftStoreSeed

/-!
A generated bit chooses any of four states of the first two
protected cells. The fixed receiver sees both outputs and a
subsequent XOR. With a longer slide it also receives the result
of their physical AND as a toggle into a third bit.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Transit.Wake
open Carrier (ray Agree)
open Arithmetic (Tape)
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option Elab.async false

variable {x : Row} {t n u m : Nat} {k : Function} {b : Bool} {v : Tape}

def waitAt (n d : Nat) := 3-(n/4)%4+4*d
def paddable (n m : Nat) := 4∣n ∧ lag n 0 m%16=14

theorem padding (e : 4∣n) (d : Nat) : paddable n (waitAt n d) := by
  refine ⟨e,?_⟩
  rw [lag,firstDue]
  unfold slide waitAt
  rw [show clock 0=4 by rfl]
  omega

theorem high (g y : Bool) (q : Nat) : ray Chart.sample (phase g y+6+16*q) 118=y := by
  rw [(Chart.secondRail.double.multiple q).repeat _ _ (by decide)]
  have f : ∀a c : Bool,(Chart.packed (phase a c+6)).testBit 117=c := by decide +kernel
  have a := f g y
  rw [Chart.bit] at a
  exact a

theorem arrive (h : start x t k b v (lag (t+190) 0 m)) (e : paddable (t+190) m) :
    ray x (slide (t+190) 0 m+118) 118=other k b := by
  have a := matched h e.1 (by have z:=e.2;omega)
  let L := slide (t+190) 0 m
  have w := e.2
  rw [lag,firstDue] at w
  obtain ⟨q,p⟩ : ∃q : Nat,t+190+128+(6+16*q)=L+118 := by
    refine ⟨(L+118-(t+190+128+6))/16,?_⟩
    unfold L slide at *
    omega
  have d := a.after (6+16*q)
  rw [←Carrier.add,←Carrier.add,p,←Nat.add_assoc (phase _ _)] at d
  exact (d 118 (by decide)).trans (high _ _ _)

def Pair (y : Row) (L : Nat) (g u : Bool) :=
  run y (L+30) 0=g ∧ run y (L+118) 0=u ∧
  run y (L+118) (-88)=g ∧ run y (L+122) (-4)=(u ^^ g)

theorem pair (h : start x t k b v (lag (t+190) 0 m)) (e : paddable (t+190) m) :
    Pair (row x (t+190) 0 m) (slide (t+190) 0 m) (low k b) (other k b) := by
  have d : Serving x (t+190) 0 m v (low k b) := deposited h
  have a := d.station.received
  rw [firstDue] at a
  have p := located x (t+190) 0 m 118
  rw [show (↑(118:Nat):Int)=118 by rfl,arrive h e] at p
  have u := d.switch (by unfold slide;omega) 0
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.neg_zero,Int.sub_zero,p] at u
  exact ⟨a,p,u⟩

def Triple (y : Row) (L : Nat) (g u : Bool) :=
  Pair y L g u ∧ Binary y (L+214124) ∧
    run y (L+214124) (-214094)=g ∧ run y (L+214124) (-214006)=u ∧
    run y (L+214128) (-4)=(run y (L+214124) 0 ^^ (g && u))

theorem triple (h : start x t k b v (lag (t+190) 0 m)) (e : paddable (t+190) m)
    (l : ample (t+190) 0 m) :
    Triple (row x (t+190) 0 m) (slide (t+190) 0 m) (low k b) (other k b) := by
  have d : Serving x (t+190) 0 m v (low k b) := deposited h
  obtain ⟨_,_,a,c,z,u⟩ := d.cascade l
  have p := pair h e
  rw [p.2.1] at c z
  exact ⟨p,u,a,c,z⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
