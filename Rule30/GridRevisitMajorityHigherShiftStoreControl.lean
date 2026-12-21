import Rule30.GridRevisitMajorityHigherShiftStoreSwitch

/-!
One stationary site receives three inputs. The first is generated
by the oscillator processor, the others come from its eastern wake.
At the second and third appointments the next writes at one fixed
western site perform controlled XOR and AND-controlled XOR. The
upper operands need not be independent of the first.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray)
open Arithmetic (Tape)
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {n m i j d : Nat} {v : Tape} {b : Bool}

theorem Serving.passage (h : Serving x n i m v b) (l : n+16*j≤slide n i m+j)
    (g : j≤214124) (p : j%4=2)
    (f : ∀t : Nat,t%4=2 → ray Chart.sample t j=ray Chart.sample (t+d) j) :
    run (row x n i m) (slide n i m+j) 0=ray x (slide n i m+j+d) j := by
  obtain ⟨q,a⟩ := align h g l
  have u := a.after d
  rw [←Carrier.add,←Carrier.add] at u
  rw [located,a _ (Int.le_refl _),u _ (Int.le_refl _)]
  exact f _ (by unfold slide;omega)

def ample (n i m : Nat) := n+16*214124≤slide n i m+214124

theorem enough {w : Nat} (p : 114710≤w) : ample n i w := by unfold ample slide;omega

theorem Serving.ready (h : Serving x n i m v b) (p : ample n i m) (q : Nat) :
    Chart.Adds (ray x (slide n i m+214124+4*q)) := by
  obtain ⟨k,u⟩ := align h (j:=214124) (t:=slide n i m+214124+4*q)
    (by decide) (by unfold ample at p;omega)
  obtain ⟨a,c⟩ : 4∣slide n i m+214124+4*q+4*k := by unfold slide;omega
  rw [c] at u
  exact (Chart.count a).copy u

theorem Serving.loop (h : Serving x n i m v b) (p : ample n i m) :
    Binary (row x n i m) (slide n i m+214124) := by
  intro q
  have a := h.ready p q
  have e (q : Nat) (j : Int) :
      cell (row x n i m) (slide n i m+214124) q j=
        ray x (slide n i m+214124+4*q) j := by
    rw [cell,←place x n i m,show j-214124-↑(4*q:Nat)=
      ↑(slide n i m)+j-↑(slide n i m+214124+4*q:Nat) by omega]
  simp only [e,Nat.mul_succ,←Nat.add_assoc,Carrier.add x (slide n i m+214124+4*q) 4]
  exact ⟨a.low,a.middle,a.high⟩

def Cascade (y : Row) (L : Nat) (b : Bool) :=
  let u := run y (L+118) 0
  let z := run y (L+214124) 0
  run y (L+30) 0=b ∧
    run y (L+122) (-4)=(u ^^ b) ∧
    run y (L+214124) (-214094)=b ∧
    run y (L+214124) (-214006)=u ∧
    run y (L+214128) (-4)=(z ^^ (b && u)) ∧ Binary y (L+214124)

theorem Serving.cascade (h : Serving x n 0 m v b) (p : ample n 0 m) :
    Cascade (row x n 0 m) (slide n 0 m) b := by
  let y := row x n 0 m
  let L := slide n 0 m
  have a := h.station.received
  rw [firstDue] at a
  have f := h.passage (j:=30) (by unfold ample at p;omega) (by decide) (by decide) Chart.pass30
  have g := h.passage (j:=118) (by unfold ample at p;omega) (by decide) (by decide) Chart.pass118
  rw [a,show slide n 0 m+30+214094=L+214124 by unfold L;omega] at f
  rw [show slide n 0 m+118+214006=L+214124 by unfold L;omega] at g
  have u : run y (L+214124) (-214094)=b := by
    rw [f,←place x n 0 m,show ↑(slide n 0 m)+↑(30:Nat)-↑(L+214124:Nat)= -214094 by unfold L;omega]
  have v' : run y (L+214124) (-214006)=run y (L+118) 0 := by
    rw [g,←place x n 0 m,show ↑(slide n 0 m)+↑(118:Nat)-↑(L+214124:Nat)= -214006 by unfold L;omega]
  have c := (h.switch (by unfold ample at p;omega) 0).2
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.neg_zero,Int.sub_zero] at c
  have r := (h.loop p 0).2.2
  have z : cell y (L+214124) 0 30=b := by simpa [cell] using u
  have s : cell y (L+214124) 0 118=run y (L+118) 0 := by simpa [cell] using v'
  rw [z,s] at r
  refine ⟨a,c,u,v',?_,h.loop p⟩
  exact r

theorem Offers.cascade {F : Device} {t : Nat} (h : Offers F t b) (r : Nat) (w : List Bool)
    (q : List Job) (v : Tape) (p : 114710≤m) :
    Cascade (board F t r w q 0 m v) (slide (release t r w q) 0 m) (answer b w q) :=
  (h.serve r w q 0 m v).cascade (enough p)

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
