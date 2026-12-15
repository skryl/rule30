import Rule30.CompassGrowthCounterSealCone

/-!
The sparse replay starts one tick before the terminal X write.
Its entire row is a translation of the unedited computation.
The two subsequent diagnostic interventions touch only sites 14
and 13 respectively.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Stop (detector)

theorem check {z : Row} (h : Queue.Flare.Socket z 0) :
    (detector.eventually z ↔ z 13=false) ∧
      (z 13=false → detector.fires (run z 26) ∧
        ∀ t<26, ¬detector.fires (run z t)) := by
  refine ⟨event h,?_⟩
  intro e
  have a := h.sent e
  exact ⟨(Stop.fires _).mpr a.1,fun t ht g => a.2 t ht ((Stop.fires _).mp g)⟩

namespace Race
variable (x y : Nat)

def patch := localRow
  (Compare.visited machine (beginAt x y) (mark x y)).data (stage x y).depth

theorem exact_patch :
    patch x y=(launch x y).near (time x y (mark x y)) := by
  have a := (stage x y).slice (stamp x y)
  rw [(proper x y).row] at a
  have g : (Compare.visited machine (beginAt x y) (mark x y)).data=
      Ruler.frame (initial machine (beginAt x y)).data (time x y (mark x y)) :=
    ((installed machine (beginAt x y)).trajectory (mark x y)).2.1
  rw [patch,g]
  exact a.symm

theorem one :
    run (patch x y) 1 12=false ∧ run (patch x y) 1 13=false ∧
      run (patch x y) 1 14=decide (x≤y) := by
  obtain ⟨l,r,h,_⟩ := response x y
  rw [exact_patch,Board.near_run,stamp]
  have g (b : Board) (t : Nat) (v : Bool)
      (a : run b.seed t (b.target-1)=false)
      (c : run b.seed t b.target=false)
      (d : run b.seed t (b.target+1)=v) :
      b.near t 12=false ∧ b.near t 13=false ∧ b.near t 14=v := by
    have e : b.target=13*↑b.station+13 := by
      unfold Board.target Queue.Flare.terminal Queue.Flare.gate
      omega
    simp only [Board.near,PhaseReader.atSite]
    rw [show 13*↑b.station+12=b.target-1 by omega,←e,show 13*↑b.station+14=b.target+1 by omega]
    exact ⟨a,c,d⟩
  exact g _ _ _ l r h

theorem two :
    Queue.Flare.Socket (run (patch x y) 2) 0 ∧
      run (patch x y) 2 13=decide (x≤y) := by
  have a : time x y (mark x y)+2=(launch x y).delay := by
    rw [show (2:Nat)=1+1 by decide,←Nat.add_assoc,stamp];rfl
  rw [exact_patch,Board.near_run,a]
  exact ⟨(launch x y).short,(launch x y).local_value.trans (decision x y)⟩

theorem diagnostic :
    detector.eventually (run (patch x y) 2) ↔ detector.eventually (code.row (Growth.input x y)) := by
  rw [(check (two x y).1).1,(two x y).2,compares];simp

theorem prior (v : Bool) :
    let z := replace (run (patch x y) 1) 14 v
    Queue.Flare.Socket (run z 1) 0 ∧ run z 1 13=v := by
  let a := run (patch x y) 1
  let z := replace a 14 v
  have d (i : Int) (h : i<14) : z i=a i := by rw [show z=replace a 14 v from rfl,
    replace,if_neg (by omega)]
  constructor
  · apply Stop.Wave.below (two x y).1
    intro i hi
    change i<13 at hi
    change step z i=step a i
    rw [step,step,d _ (by omega),d _ (by omega),d _ (by omega)]
  obtain ⟨l,c,_⟩ := one x y
  change localRule (z 12) (z 13) (z 14)=v
  rw [d _ (by decide),d _ (by decide),show a 12=false from l,show a 13=false from c]
  simp [z,replace,localRule]

theorem later (v : Bool) :
    let z := replace (run (patch x y) 2) 13 v
    Queue.Flare.Socket z 0 ∧ z 13=v := by
  constructor
  · apply Stop.Wave.below (two x y).1
    intro i hi
    change i<13 at hi
    rw [replace,if_neg (by omega)]
  simp [replace]

end Race
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
