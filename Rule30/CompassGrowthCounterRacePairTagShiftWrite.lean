import Rule30.CompassGrowthCounterRacePairTagShiftCode

/-!
The second read of every pair is also available two sites
east. At the shift this physical wire writes the presence of
the pending zero into the next row. Both the original value
and either possible replacement of this one wire are covered.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

structure Wire (z : Row) (v : Bool) : Prop where
  head : read z=v
  copy : z 10=(!v)
  guard : z 11=true

variable {n k i t : Nat} {z : Row} {v : Bool}

theorem Wire.input (a : Wire z v) (b : Bool) :
    let w := Growth.replace z 10 (!b)
    w 10=(!b) ∧ (∀j,j≠10 → w j=z j) ∧ step w 11=b := by
  refine ⟨if_pos rfl,fun _ e => if_neg e,?_⟩
  change localRule (Growth.replace z 10 (!b) 10) (Growth.replace z 10 (!b) 11)
    (Growth.replace z 10 (!b) 12)=b
  simp [Growth.replace,a.guard,localRule]

theorem Wire.write (a : Wire z v) : step z 11=v := by
  change localRule (z 10) (z 11) (z 12)=v
  simp [localRule,a.copy,a.guard]

theorem dry_wire (l : i<4*block n) : Wire (run (dry n) (slot i+1)) false := by
  have m : slot i+11≤finish (amount n) := by rw [←last_slot];unfold slot;omega
  unfold finish at m
  have p (j : Int) (b : j≤11) :
      run (dry n) (slot i+1) j=Queue.Flare.bit (12+39*10+j) := by
    rw [dry,before _ _ (by unfold head;omega),periodic]
    apply Queue.Flare.same
    unfold slot;omega
  exact ⟨(dry_reads l).2,(p _ (by decide)).trans (by decide),(p _ (by decide)).trans (by decide)⟩

theorem wet_wire (h : k≤n) : Wire (run (wet n k) (slot (2*block k)+1)) true := by
  have g : k+1<amount n := by unfold amount;omega
  have l := gate_slot k
  refine ⟨(first_shift h).2,?_,?_⟩
  · rw [wet,beneath g (by omega) (by decide)]
    have a := Race.trace (k+1) (t:=slot (2*block k)+1) (d:=1) (by decide)
      (by omega) 6 (by decide)
    rw [show (17:Int)-↑(1:Nat)-↑(6:Nat)=10 by decide] at a
    rw [a];decide +kernel
  rw [wet,above _ _ _ (by unfold right;omega)]
  exact (dry_wire (n:=n) (i:=2*block k) (by unfold block;omega)).guard

theorem copied (h : k≤n) (i : Nat) :
    (source (extra n k) (2*i+1)).tape.head?=some (!(run (wet n k) (slot i+1) 10)) := by
  rw [(extra_exact h _).head (extra_live _ _ _),date_odd]
  by_cases e : i≤2*block k
  · by_cases b : i=2*block k
    · subst i
      rw [(wet_wire h).head,(wet_wire h).copy];rfl
    have g := gate_slot k
    have a : run (wet n k) (slot i+1) 10=run (dry n) (slot i+1) 10 :=
      above _ _ _ (by unfold right;unfold slot at *;omega)
    rw [a,(first_reads h (by omega : i<2*block k)).2,
      (dry_wire (by unfold block at *;omega : i<4*block n)).copy];rfl
  obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le (show change (k+1)≤slot i by
    have := gate_slot k;unfold slot at *;omega)
  have a := secure (armed (by unfold amount;omega : k+1<amount n)) d
  rw [show d%11=9 by unfold change slot at g;omega] at a
  have b := (held_loaded a).next
  rw [(later_reads h (by omega : 2*block k≤i)).2,g,Nat.add_assoc,wet,run_add,run,b.ten]
  rfl

theorem dry_copy (l : i<4*block n) :
    (source (finite n) (2*i+1)).tape.head?=some (!(run (dry n) (slot i+1) 10)) := by
  rw [finite_head (by omega),(dry_wire l).copy,aligned,decide_eq_false (by omega)]
  rfl

theorem first_item (h : k≤n) :
    let j := 4*block k+1
    let t := slot (2*block k)+1
    let a := run (code.row (finite n)) t
    let b := run (code.row (extra n k)) t
    Wire a false ∧ Wire b true ∧
    (source (finite n) j).tape.head?=some (step a 11) ∧
    (source (extra n k) j).tape.head?=some (step b 11) ∧
    (∀v,step (Growth.replace a 10 (!v)) 11=v ∧ step (Growth.replace b 10 (!v)) 11=v) := by
  have d := dry_wire (n:=n) (i:=2*block k) (by unfold block;omega)
  have m := wet_wire h
  dsimp only
  rw [finite_row,extra_row h]
  refine ⟨d,m,?_,?_,fun v => ⟨(d.input v).2.2,(m.input v).2.2⟩⟩
  · rw [d.write,finite_head (by unfold block;omega),aligned,decide_eq_false (by omega)]
  rw [m.write,extra_head,if_neg (by omega),aligned,decide_eq_false (by omega)]
  rfl

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
