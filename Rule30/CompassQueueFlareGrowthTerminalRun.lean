import Rule30.CompassQueueFlareGrowthTerminalLive
import Rule30.CompassQueueFlareFollow

/-! The direct physical probe has an explicit later deadline
than the first all-input simulation. Transfer its simulation
with each positive duration intact, including the empty case. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
open Pulse (Word)
open Prefix (alarm)
open CTS (next)

variable (w : Word)

theorem later (a : Halts next target.marked (begin w)) :
    Delay.scheme.message w≤(pick w).signal := by
  rcases split w with rfl|⟨u,b,rfl⟩
  · obtain ⟨i,g⟩ := a
    exact False.elim (Queue.silent (p:=target) (c:=begin []) rfl i g)
  rw [Delay.report,Delay.signal,chosen,ProbePlan.signal]
  have d : (plan u).extra=Delay.gap (u.length+1) := rfl
  have e : (plan u).commands.length=u.length+1 := by
    change (Wires.commands (u++[false])).length=_
    rw [Wires.size,List.length_append,List.length_singleton]
  rw [d,e,List.length_append,List.length_singleton]
  omega

theorem follows : Simulation.Follows alarm (code.row w) (Delay.scheme.code.row w) := by
  refine ⟨(detected w).symm.trans (Delay.correct w),?_⟩
  intro t h
  have g := (detected w).mpr ⟨t,h⟩
  have f := (result w).1 g
  have a : (pick w).signal≤t := Nat.le_of_not_gt (fun l => f.2 t l ((Prefix.fires _).mp h))
  exact ⟨_,Nat.le_trans (later w g) a,
    (Prefix.fires _).mpr (Delay.scheme.earliest w g).1⟩

def simulation := Delay.scheme.simulation.delayed

theorem initialized : simulation.Rel (begin w) (code.row w) :=
  ⟨_,Delay.scheme.initRel w,follows w⟩

theorem correct : Halts next target.marked (begin w) ↔ alarm.eventually (code.row w) :=
  simulation.correct (initialized w)

theorem launched (i : Nat) (h : Couple.Path target w i) :
    let t := Couple.stamp target w i
    simulation.Rel (atStep w i) (run (code.row w) t) ∧
      ∀ j<t,¬alarm.fires (run (code.row w) j) := by
  have g := Delay.scheme.clear h
  exact ⟨⟨_,Couple.Scheme.Rel.launch w i h,(follows w).shift g⟩,(follows w).quiet g⟩

theorem running (i : Nat) (j : Int) :
    (clock w).row i j=run (code.row w) (1024*i) (j+↑(1024*i:Nat)) := by
  rw [installed];rfl

theorem chronological (h : Halts next target.marked (begin w)) :
    ∃ i<Classify.bound w.length,
      let n := Focus.Path.elapsed program w i
      let s := atStep w i
      let t := 1024*n
      Couple.Path target w i ∧ target.marked s ∧
      (clock w).State s n ∧ (clock w).parse ((clock w).row n) (3*i) s.tape=true ∧
      (clock w).Mark 4 3 ((clock w).row n) ∧ simulation.Rel s (run (code.row w) t) ∧
      t<(pick w).dataTick ∧ (pick w).dataTick<(pick w).signal ∧
      first (code.row w) (pick w).signal := by
  obtain ⟨i,l,g,m,_,_,_,a,_,_⟩ := Delay.chronological w h
  have p : Couple.Path target w i := g
  obtain ⟨b,u⟩ := Focus.Path.reaches p.live
  have q : (clock w).E+Focus.Path.elapsed program w i=launch (3*i) (atStep w i).tape := u
  have r : (clock w).State (atStep w i) (Focus.Path.elapsed program w i) := ⟨3*i,b,q⟩
  refine ⟨i,l,p,m,r,((clock w).parsed q ..).mpr ⟨rfl,rfl⟩,
    ((clock w).mark (p:=target) r).mp m,(launched w i p).1,?_,?_,(result w).1 h⟩
  · rcases split w with rfl|⟨v,z,rfl⟩
    · exact False.elim (empty ((result _).1 h).rings)
    rw [chosen,ProbePlan.dataTick,show (plan v).extra=Delay.gap (v++[z]).length by
      rw [List.length_append,List.length_singleton];rfl]
    omega
  unfold ProbePlan.signal ProbePlan.dataTick
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
