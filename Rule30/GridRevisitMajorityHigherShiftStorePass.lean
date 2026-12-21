import Rule30.GridRevisitMajorityHigherShiftStoreClock
import Rule30.GridRevisitMajorityHigherShiftStoreBoard

/-!
The phase of the real carrier aligns all three cells with the same
station. The earlier passages have exactly their later values at
the appointment. No temporal trace inversion is required.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray)
open Arithmetic (Tape)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Chart

private theorem reduce {p j : Nat} (h : Closed sample p j) (z : 0<j) (t : Nat) :
    ray sample t j=(packed (t%p)).testBit (j-1) := by
  have q := (h.multiple (t/p)).repeat (t%p) j (Int.le_refl _)
  rw [Nat.mod_add_div] at q
  rw [q,bit,show (↑(j-1:Nat):Int)+1=j by omega]

theorem pass30 (t : Nat) (e : t%4=2) :
    ray sample t 30=ray sample (t+214094) 30 := by
  have h : Closed sample 8 30 := firstRail.double
  have a : ∀j : Fin 8,j.val%4=2 →
      (packed j.val).testBit 29=(packed ((j.val+214094)%8)).testBit 29 := by decide +kernel
  have g := a ⟨t%8,by omega⟩ (by simp;omega)
  dsimp only at g
  rw [show (t%8+214094)%8=(t+214094)%8 by omega] at g
  exact (reduce (j:=30) h (by decide) t).trans
    (g.trans (reduce (j:=30) h (by decide) (t+214094)).symm)

theorem pass118 (t : Nat) (e : t%4=2) :
    ray sample t 118=ray sample (t+214006) 118 := by
  have h : Closed sample 16 118 := secondRail.double
  have a : ∀j : Fin 16,j.val%4=2 →
      (packed j.val).testBit 117=(packed ((j.val+214006)%16)).testBit 117 := by decide +kernel
  have g := a ⟨t%16,by omega⟩ (by simp;omega)
  dsimp only at g
  rw [show (t%16+214006)%16=(t+214006)%16 by omega] at g
  exact (reduce (j:=118) h (by decide) t).trans
    (g.trans (reduce (j:=118) h (by decide) (t+214006)).symm)

theorem transfer {t j d : Nat} (l : 16*214124≤t) (e : t%4=2) (g : j≤214124)
    (f : ∀u : Nat,u%4=2 → ray sample u j=ray sample (u+d) j) :
    ray seed t j=ray seed (t+d) j := by
  obtain ⟨m,q⟩ := settled seed.mark l
  have w := q.after d
  rw [←Carrier.add,←Carrier.add] at w
  rw [q _ (by omega),w _ (by omega)]
  exact f _ (by omega)

end Chart

variable {x : Row} {n m j d : Nat} {v : Tape} {b : Bool}

private theorem cross (h : Serving x n 2 m v b) (l : j+d=214124) (e : j%4=2)
    (f : ∀u : Nat,u%4=2 → ray Chart.sample u j=ray Chart.sample (u+d) j) :
    run (row x n 2 m) (slide n 2 m+j) 0=run (row x n 2 m) (date n 2 m) (↑j-site 2) := by
  have g : run (row x n 2 m) (slide n 2 m+j) 0=ray x (slide n 2 m+j) j := by
    rw [row,view_run,view,ray,show -↑(slide n 2 m)+0=(j:Int)-↑(slide n 2 m+j:Nat) by omega]
  rw [g,observe,show site 2+(↑j-site 2)=j by omega]
  let q := slide n 2 m+j-n
  have a : n+q=slide n 2 m+j := by unfold q slide;omega
  have c : n+(q+d)=date n 2 m := by unfold date;rw [Chart.addresses.2.2];omega
  have y : (j:Int)≤site 2-1 := by rw [Chart.addresses.2.2];omega
  have u := (show Stored x n 2 v (lag n 2 m) b from h).earlier
  have p := u.after q j y
  have r := u.after (q+d) j y
  have o : wait (clock 2)≤offset n 2 v (lag n 2 m) := Transit.Wake.late _ _ _
  have w : 16*214124≤wait (clock 2) := by decide +kernel
  rw [←a,←c,Carrier.add,Carrier.add x,p,r,pattern,←Carrier.add,←Carrier.add,←Nat.add_assoc]
  apply Chart.transfer _ _ (by omega) f
  · omega
  unfold slide at a
  omega

theorem Serving.passes (h : Serving x n 2 m v b) :
    let y := row x n 2 m
    let t := slide n 2 m
    run y (t+30) 0=v 0 ∧ run y (t+118) 0=v 1 ∧ run y (t+214124) 0=b := by
  have a := h.lower (k:=0) (by decide)
  have c := h.lower (k:=1) (by decide)
  rw [Chart.addresses.1] at a
  rw [Chart.addresses.2.1] at c
  have g := h.station.received
  rw [date,Chart.addresses.2.2] at g
  exact ⟨(cross h (by decide) (by decide) Chart.pass30).trans a,
    (cross h (by decide) (by decide) Chart.pass118).trans c,g⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
