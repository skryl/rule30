import Rule30.GridRevisitMajorityHigherShiftStoreAdd

/-!
Use the generated answer as a control in the low address.
At the next stationary passage, the answer determines whether
to toggle the passing bit. The same control repeats every eight
ticks in the moving coordinates.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray Agree)
open Arithmetic (Tape)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Chart

theorem firstAt (t : Nat) (e : t%4=2) :
    ray sample t 30=ray sample (t+214006) 30 := by
  rw [pass30 t e,show t+214094=t+214006+8*11 by omega]
  exact (firstRail.double.multiple 11).repeat _ _ (Int.le_refl _)

theorem middleAt (t : Nat) (e : t%4=2) :
    ray sample (t+4) 118=(ray sample t 118 ^^ ray sample t 30) := by
  obtain ⟨q,h⟩ : 4∣t+214006 := by omega
  have a := (count q).middle
  rw [←h,←Carrier.add,show t+214006+4=t+4+214006 by omega,
    ←pass118 _ (by omega),←pass118 _ e,←firstAt _ e] at a
  exact a

end Chart

variable {x : Row} {n i m j t : Nat} {v : Tape} {b : Bool}

theorem align (h : Serving x n i m v b) (g : j≤214124) (l : n+16*j≤t) :
    ∃d : Nat,Agree j (ray x t) (ray Chart.sample (t+4*d)) := by
  have p : 1<site i := by
    by_cases e : i=0
    · rw [e,Chart.addresses.1];decide
    have a := seed.mark.low i;unfold site;omega
  have u := (show Stored x n i v (lag n i m) b from h).earlier
  let z := offset n i v (lag n i m)
  have a : Mark (pattern n i v (lag n i m)) n := by
    have w := seed.mark.after (n+1+7+4*z)
    rw [Nat.zero_add,show n+1+7+4*z=n+4*(2+z) by omega] at w
    obtain ⟨wa,wb⟩ := w
    rw [cycle] at wa wb
    change Mark (ray seed (n+1+7+4*z)) n
    rw [show n+1+7+4*z=n+4*(2+z) by omega]
    exact ⟨wa,wb⟩
  have c : Mark (ray x n) n := by
    constructor
    · exact fun k e=>(u k (by omega)).trans (a.left _ e)
    rw [u 1 (by omega)]
    exact a.bit
  obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨d,h'⟩ := (Chart.converge c j g).after z'
  rw [←Carrier.add,←Nat.add_assoc] at h'
  exact ⟨d,h'⟩

theorem place (x : Row) (n i m t : Nat) (j : Int) :
    run (row x n i m) t (↑(slide n i m)+j-↑t)=ray x t j := by
  rw [row,view_run,view,ray,show -↑(slide n i m)+(↑(slide n i m)+j-↑t)=j-↑t by omega]

theorem located (x : Row) (n i m j : Nat) :
    run (row x n i m) (slide n i m+j) 0=ray x (slide n i m+j) j := by
  rw [←place x n i m,show (↑(slide n i m)+(j:Int)-↑(slide n i m+j:Nat))=0 by omega]

theorem firstDue (n m : Nat) : date n 0 m=slide n 0 m+30 := by
  rw [date,Chart.addresses.1];rfl

theorem Serving.switch (h : Serving x n 0 m v b) (l : n+16*118≤slide n 0 m+118) (q : Nat) :
    let y := row x n 0 m
    let t := slide n 0 m+118+8*q
    run y t (-88-↑(8*q:Nat))=b ∧ run y (t+4) (-4-↑(8*q:Nat))=(run y t (-↑(8*q:Nat)) ^^ b) := by
  let L := slide n 0 m
  let t := L+118+8*q
  have a := (h.repeats (11+q)).1
  rw [firstDue,show clock 0=4 by rfl,show slide n 0 m+30+4*2*(11+q)=t by unfold t L;omega,
    show -↑(4*2*(11+q):Nat)= -88-↑(8*q:Nat) by omega] at a
  refine ⟨a,?_⟩
  obtain ⟨d,g⟩ := align (j:=118) (t:=t) h (by decide) (by unfold t L;omega)
  have f := g.after 4
  rw [←Carrier.add,←Carrier.add] at f
  have u : ray x t 30=b := by
    rw [←place x n 0 m,show ↑(slide n 0 m)+(30:Int)-↑t= -88-↑(8*q:Nat) by unfold t L;omega]
    exact a
  have e : (t+4*d)%4=2 := by unfold t L slide;omega
  have w := Chart.middleAt _ e
  rw [←f _ (by decide),←g _ (by decide),←g _ (by decide),u] at w
  have p := place x n 0 m (t+4) 118
  have s := place x n 0 m t 118
  rw [show ↑(slide n 0 m)+(118:Int)-↑(t+4:Nat)= -4-↑(8*q:Nat) by unfold t L;omega,w] at p
  rw [show ↑(slide n 0 m)+(118:Int)-↑t= -↑(8*q:Nat) by unfold t L;omega] at s
  rw [←s] at p
  exact p

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
