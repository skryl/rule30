import Rule30.CompassBellCrestFocusPhysical

/-!
The fixed six-cell word 100010 at minus one through four fires
at the exact start of the marked command, eleven ticks before
the two-cell alarm. Its detector is checked at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire

def marker : Detector := ⟨-1,[true,false,false,false,true,false],by decide⟩

variable {s : CTS.Config model.prog} {x : Row} {t : Nat}

theorem spelling : marker.fires x ↔ x (-1)=true ∧ x 0=false ∧ x 1=false ∧
    x 2=false ∧ x 3=true ∧ x 4=false := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,
      h ⟨4,by decide⟩,h ⟨5,by decide⟩⟩
  rintro ⟨a,b,c,d,e,f⟩ ⟨j,l⟩
  change j<6 at l
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  exact f

theorem beginsNow (p : sim.Rel s x) : marker.fires x ↔ model.marked s := by
  have h := west p (!x 4) (t:=0) (by decide)
  rw [original,run] at h
  obtain ⟨a,b,c,_⟩ := commandPrefix p
  rw [spelling,←markedNow p]
  exact ⟨fun u => u.2.2.2.2.2,fun e => ⟨h 1,h.current,a,b,c,e⟩⟩

theorem noMatch : ∀ k : Fin 12,∀ z∈Blind.route false k.val,
    ¬(ground k.val 1=true ∧ clock k.val=false ∧ z.testBit 0=false ∧ z.testBit 1=false ∧
      z.testBit 2=true ∧ z.testBit 3=false) := by decide +kernel

theorem dark (p : sim.Rel s x) (m : ¬model.marked s) (l : t<13) :
    ¬marker.fires (run x t) := by
  have a := original x
  have b : x 4=true := by
    cases r : x 4 with
    | true => rfl
    | false => exact (m ((markedNow p).mp r)).elim
  rw [b] at a
  change probe x false=x at a
  rw [spelling]
  rintro ⟨u,w,g,c,d,e⟩
  by_cases r : t<12
  · have y := west p false r
    have z := tracks p false (t:=t) (by omega)
    rw [a] at y z
    obtain ⟨k,q,f⟩ := z
    apply noMatch ⟨_,r⟩ k q
    exact ⟨(y 1).symm.trans u,y.current.symm.trans w,(f 0 (by decide)).trans g,
      (f 1 (by decide)).trans c,(f 2 (by decide)).trans d,(f 3 (by decide)).trans e⟩
  obtain rfl : t=12 := by omega
  have y := west p false (t:=11) (by decide)
  rw [a] at y
  have q := delayed p 11 (by decide)
  rw [←b,identity,Canal.atZero] at q
  have z : run x 12 0=true := (y.next q).current
  rw [z] at w
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
open Bell.Crest.Scan.Split.Grid.Series (Bank)

def immediateSim : Simulation (@CTS.next model.prog) model.marked marker where
  Rel := sim.Rel
  finish := by
    intro _ _ p m
    exact ⟨0,(beginsNow p).mpr m⟩
  advance := by
    intro s x p m
    refine ⟨13,by decide,?_,fun _ l => dark p m l⟩
    rcases p with ⟨a,j,e,rfl,rfl⟩
    exact ⟨a,j+1,onwards e m,(Bell.Crest.Scan.Split.Grid.advance _ _).symm,moves a _⟩

theorem immediateVerdict (a : Bank) :
    marker.eventually (Series.code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed :=
  (immediateSim.correct (init a)).symm

theorem first {a : Bank} (h : a.hit) :
    marker.fires (run (Series.code.row a.seed) (13*a.testAt)) ∧
    ∀ t<13*a.testAt,¬marker.fires (run (Series.code.row a.seed) t) := by
  rw [installed]
  constructor
  · exact (beginsNow (s:=a.atStep a.testAt) (x:=scene a a.testAt)
      ⟨a,_,a.live,rfl,rfl⟩).mpr (a.first h).2
  intro t l
  have u : t/13<a.testAt := by omega
  have e : ready a (t/13) := fun i r => a.live i (by omega)
  have p : sim.Rel (a.atStep (t/13)) (scene a (t/13)) := ⟨a,_,e,rfl,rfl⟩
  have q := dark p (a.live _ u) (t:=t%13) (by omega)
  rwa [scene,←run_add,show 13*(t/13)+t%13=t by omega] at q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
