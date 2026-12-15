import Rule30.CompassGrowthCounterTwinControl

/-!
The symmetric layout realizes the same three-label program.
Transport the source visits by physical elapsed time. Strict right
edge growth guarantees a unique time even at the trapped state.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Stop (detector)
open Race (machine stage mark beginAt)

theorem injective (b : Board) {t u : Nat} (e : run b.seed t=run b.seed u) : t=u := by
  have f := b.last t
  have g := b.last u
  rw [e] at f
  have j : b.pos t=b.pos u := by
    rcases Nat.lt_trichotomy (b.pos t) (b.pos u) with l|l|l
    · have v := f.2 (b.pos u) (by omega)
      rw [g.1] at v
      contradiction
    · exact l
    have v := g.2 (b.pos t) (by omega)
    rw [f.1] at v
    contradiction
  unfold Board.pos at j
  omega

def Rel (c : State 2) (z : Row) := ∃ x y t,
  Race.On x y c (run (Race.launch x y).seed t) ∧ z=run (launch x y).seed t

variable (x y : Nat)

theorem deadline {z : Row} {c : State 2} (h : Race.On x y c z) (l : y<x) {t : Nat}
    (a : z=run (Race.launch x y).seed t) : t≤(launch x y).delay := by
  rw [(fitted x y).1]
  cases h with
  | visit j g =>
    have r : Race.time x y j+1≤(stage x y).delay := ((Race.proper x y).interval g).1
    have d := injective (Race.launch x y) a
    omega
  | finalY _ =>
    have d := injective (Race.launch x y) a
    omega
  | done _ =>
    have d : (stage x y).delay+1=t := injective (Race.launch x y) a
    omega
  | trapped m _ => omega

theorem final {t : Nat} {c : State 2}
    (h : Race.On x y c (run (Race.launch x y).seed t))
    (g : Two.stopped machine c) : detector.eventually (run (launch x y).seed t) := by
  have e := Race.finish x y h g
  have a : Stop.detector.eventually (Race.launch x y).seed := by
    obtain ⟨r,h0⟩ := e
    exact ⟨t+r,by rw [run_add];exact h0⟩
  have l := (Race.event x y).mp a
  have d := deadline x y h l (t:=t) rfl
  have u : t≤(launch x y).arrival := by unfold Board.arrival;omega
  exact ⟨(launch x y).arrival-t,by rw [←run_add,Nat.add_sub_of_le u];exact (first x y l).1⟩

def simulation : Two.Realizes machine detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨x,y,t,h,rfl⟩ g
    exact final x y h g
  advance := by
    rintro _ _ ⟨x,y,t,h,rfl⟩ g
    obtain ⟨r,a,z,_⟩ := Race.advance x y h g
    rw [←run_add] at z
    refine ⟨r,a,⟨x,y,t+r,z,(run_add _ _ _).symm⟩,?_⟩
    intro j hj hit
    rw [←run_add] at hit
    have l := (event x y).mp ⟨_,hit⟩
    have d := deadline x y z l (t:=t+r) rfl
    exact (launch x y).safe (by omega : t+j≤_) hit

theorem prepared : simulation.Rel (beginAt x y) (code.row (Growth.input x y)) := by
  rw [prepared_row]
  have a := Race.On.visit (x:=x) (y:=y) 0 (Nat.zero_le _)
  rw [show Race.time x y 0=0 from rfl,show Race.atStep x y 0=beginAt x y from rfl] at a
  have e (z : Row) : z=run z 0 := rfl
  exact ⟨x,y,0,a,e _⟩

theorem correct :
    Halts (Two.step machine) (Two.stopped machine) (beginAt x y) ↔
      detector.eventually (code.row (Growth.input x y)) :=
  simulation.correct (prepared x y)

theorem compares :
    detector.eventually (code.row (Growth.input x y)) ↔ y<x := by
  rw [prepared_row,event]

theorem shared (h : y<x) :
    let r := (launch y x).arrival
    detector.fires (run (code.row (Growth.input x y)) r) ∧
      (∀ t<r, ¬detector.fires (run (code.row (Growth.input x y)) t)) ∧
      ¬detector.eventually (code.row (Growth.input y x)) := by
  dsimp only
  rw [prepared_row,prepared_row,←(swapped x y).2.2.2.2.2.2]
  exact ⟨(first x y h).1,(first x y h).2,fun e => absurd ((event y x).mp e) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
