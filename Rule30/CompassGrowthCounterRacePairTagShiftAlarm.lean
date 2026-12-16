import Rule30.CompassGrowthCounterRacePairTagShiftStation

/-!
A pulse that reaches site 11 before exhaustion installs an
indefinite shift. Removing only that site at the true handoff
restores the entire unshifted orbit. The delayed alarm is exact,
including all transient rows before either change.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Queue.Flare (bit)
open Center.Reverse (word)

variable {n k i t : Nat} {z : Row}

theorem protected_dark (a : Beacon.Armed z 0) (t : Nat) :
    ¬detector.fires (run z t) :=
  fun f => (Nand.held_safe (secure a t) (by omega)).1.2 ((fires _).mp f)

private theorem approach (h : k≤n) (l : t<change (k+1)) :
    ¬detector.fires (run (wet n k) t) := by
  have g : k+1<amount n := by unfold amount;omega
  by_cases e : t+6≤change (k+1)
  · have b := absent (amount n) (t:=t) (by unfold change at l;unfold finish;omega)
    rw [fires,Nand.endNow,wet]
    repeat' rw [above _ _ _ (by unfold right;omega)]
    exact b
  let d := change (k+1)-t
  have m : d≤5 ∧ 0<d := by unfold d;omega
  have q (j : Int) (a : 6≤j) (b : j≤11) :
      run (wet n k) t j=cell d (17-↑d-j).toNat := by
    rw [wet,beneath g (by omega) (by omega)]
    have f := Race.trace (k+1) (t:=t) (d:=d) (by omega) (by unfold d;omega)
      (17-↑d-j).toNat (by omega)
    rwa [show (17:Int)-↑d-↑(17-↑d-j).toNat=j by omega] at f
  rw [fires,Nand.endNow]
  repeat' rw [q _ (by decide) (by decide)]
  exact (by unfold Nand.endNow;decide +kernel :
    ∀i : Fin 6,0<i.val → ¬Nand.endNow (fun j => cell i.val (17-↑i.val-j).toNat))
    ⟨d,by omega⟩ (by dsimp;omega)

theorem wet_never (h : k≤n) (t : Nat) : ¬detector.fires (run (wet n k) t) := by
  by_cases l : t<change (k+1)
  · exact approach h l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [run_add]
  exact protected_dark (armed (by unfold amount;omega : k+1<amount n)) _

def issue (i : Nat) := slot i+2
def pressed (n i : Nat) := Growth.replace (run (dry n) (issue i)) 11 true

theorem shut (l : i+2≤4*block n) :
    run (dry n) (issue i) 11=false ∧ Beacon.Armed (pressed n i) 0 := by
  have m : issue i+20≤finish (amount n) := by rw [←last_slot];unfold issue slot;omega
  unfold finish at m
  have a (j : Int) (b : j≤13) : run (dry n) (issue i) j=ether j := by
    rw [dry,before _ _ (by unfold head;omega),periodic,ether]
    apply Queue.Flare.same
    unfold issue slot;omega
  have f (j : Int) (b : j≤13) : pressed n i j=stopRow j := by
    rw [pressed,Growth.replace,stopRow,Growth.replace,a j b]
  refine ⟨(a 11 (by decide)).trans (by decide),?_,?_⟩
  · exact Stop.Wave.below high.live (fun j e => f j (by change j<13 at e;omega))
  rw [f _ (by decide)]
  exact high.held

theorem handoff (h : k≤n) :
    let u := issue (2*block k)
    let a := run (dry n) u
    let b := run (wet n k) u
    a 11=false ∧ b 11=true ∧ (∀j,j≠11 → a j=b j) ∧
    Growth.replace a 11 true=b ∧ Growth.replace b 11 false=a := by
  have l : k+1<amount n := by unfold amount;omega
  have f (j : Int) (b : j≤11) :
      run (wet n k) (change (k+1)) j=stopRow j := by
    rw [wet,beneath l (Nat.le_refl _) (by omega),(under _).1]
  have d (j : Int) (b : j≤11) :
      run (dry n) (change (k+1)) j=ether j := by
    rw [dry,before _ _ (by unfold head change;omega),periodic,ether]
    apply Queue.Flare.same
    unfold change;omega
  have q (j : Int) (e : j≠11) :
      run (dry n) (change (k+1)) j=run (wet n k) (change (k+1)) j := by
    by_cases b : j≤11
    · rw [f j b,d j b,stopRow,Growth.replace,if_neg e]
    exact ((reset l).2 j (by omega)).symm
  dsimp only [issue]
  rw [gate_slot]
  have x := (d 11 (by decide)).trans (by decide : ether 11=false)
  have y := (f 11 (by decide)).trans (by decide : stopRow 11=true)
  refine ⟨x,y,q,?_,?_⟩
  · funext j;rw [Growth.replace];split
    · rename_i e;rw [e,y]
    exact q _ (by assumption)
  funext j;rw [Growth.replace];split
  · rename_i e;rw [e,x]
  exact (q _ (by assumption)).symm

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
