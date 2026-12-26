import Rule30.SuccinctWestPairLoop

/-! The first possibly active pair can be placed arbitrarily far
to the west. All other sites behind its eleven rays are unrestricted
for these statements, including throughout the approach. -/
namespace Rule30.Succinct.West.Wave.Pair
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Dock (alarm fires)
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] Rule30.run

def date (k : Nat) := 8576*k+245
def left (k : Nat) : Int := -↑(date k)
def stock := pattern 4 260

variable {x : Row} {u v : Bool} {k : Nat}

theorem align (k : Nat) (i : Int) : stock (left k+i)=pattern 4 15 i := by
  unfold stock pattern
  change Barrier.blue.testBit (((260+(left k+i))%67).toNat)=
    Barrier.blue.testBit (((15+i)%67).toNat)
  congr 2
  unfold left date
  omega

theorem east (h : View x (left k) (seed u v)) (i : Int) (a : left k+11≤i) :
    x i=stock i := by
  have p := h.2 (i-(left k+11)).toNat
  have e : left k+11+↑(i-(left k+11)).toNat=i := by omega
  rw [←e,p,Int.add_assoc,align,supply,pattern,pattern,
    show (15:Int)+(11+↑(i-(left k+11)).toNat)=26+↑(i-(left k+11)).toNat by omega]

theorem result (h : View x (left k) (seed u v)) (j i : Nat) (l : j≤11) (z : i<5) :
    run x (8576*k+(234+j)) ↑i=(evolve (near u v) j).testBit (11-j+i) := by
  have r := cruise h k
  rw [run_add,near,←Dock.evolve_add,←probe r _ _ (by omega)]
  congr 1
  unfold left date
  omega

theorem quiet (h : View x (left k) (seed u v)) (t : Nat) (l : t<date k) :
    ¬alarm.fires (run x t) := by
  by_cases b : t<8576*k+234
  · apply Dock.prior 260
    exact fun i a => east h i (by unfold left date;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  unfold date at l
  rw [Nat.add_assoc,fires]
  intro e
  apply early u v ⟨j,by omega⟩
  intro i
  exact (result h j i.val (by omega) i.isLt).symm.trans (e i.val i.isLt)

theorem wordAt (h : View x (left k) (seed u v)) (i : Nat) (b : i<5) :
    run x (date k) ↑i=((u && v) && (11:Nat).testBit i) := by
  have z := result h 11 i (by decide) b
  rw [Nat.sub_self,Nat.zero_add] at z
  exact z.trans (later u v ⟨i,b⟩)

theorem receive (h : View x (left k) (seed u v)) :
    run x (date k) 0=(u && v) ∧ (alarm.fires (run x (date k)) ↔ (u && v)=false) := by
  have a : run x (date k) 0=(u && v) := by
    simpa only [Int.natCast_zero, show (11:Nat).testBit 0=true by decide,Bool.and_true] using
      wordAt h 0 (by decide)
  rw [fires]
  refine ⟨a,fun f => a.symm.trans (f 0 (by decide)),?_⟩
  intro e i l
  rw [wordAt h i l,e,Bool.false_and]

end Rule30.Succinct.West.Wave.Pair
