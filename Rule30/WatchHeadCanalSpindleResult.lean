import Rule30.WatchHeadCanalSpindleTiming
import Rule30.WatchHeadCanalSpindleSimulation

/-! Every occupied first mark, including low literal heads,
is essential to the stationary break. The productive negative
keeps issuing raw Queue moves forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Seven.Edge
open Sound
open Compass.Pulse (Word)

theorem result (w : Word) (h : w.length≤3) :
    let x := code.row w
    let a := Halts CTS.next target.marked (CTS.initial program w)
    (alarmBit.eventually x ↔ a) ∧ (Failed x ↔ a) ∧ (Rings x ↔ ¬a) ∧
    (a ↔ ∃s,tape s=w ∧ ∃i,Binary.Report (sender s) [2,0] 1 i 0) := by
  obtain ⟨s,rfl⟩ := all w h
  dsimp only
  rw [placed]
  change _ ∧ _ ∧ _ ∧ (marked s ↔ _)
  refine ⟨(alarm s).trans (outcome s).symm,(breaks s).trans (outcome s).symm,
    ⟨fun v a => v.safe.2 ((breaks s).mpr ((outcome s).mp a)),?_⟩,⟨?_,?_⟩⟩
  · intro v
    exact forever s (Bool.eq_false_iff.mpr (mt (outcome s).mpr v))
  · exact fun a => ⟨s,rfl,(reported s).mpr ((outcome s).mp a)⟩
  rintro ⟨u,e,r⟩
  have g := (outcome u).mpr ((reported u).mp r)
  unfold marked source at *
  rwa [e] at g

theorem firstMark (s : Case) (h : positive s=true) :
    let x := start s
    let t := contact s
    let u := arrival s
    t<u ∧ tick s (command s)=t ∧
    (∀i<command s,¬Binary.Report (sender s) [2,0] 1 i 0) ∧
    Binary.Report (sender s) [2,0] 1 (command s) 0 ∧
    Break x u ∧ Port.Clear x (attempts s) ∧ Port.sample x (attempts s)=false ∧
    (∀v,¬alarmBit.fires (history s t (ray s) v) ∧
      history s t (ray s) (v+13) 0=history s t (ray s) v 0) :=
  ⟨after h,trueTime s h,fun i l a => (skips s h).2 i l ((rawAt s i).mp a),
   (rawAt s _).mpr (skips s h).1,sound s h,(samples s h).1,(samples s h).2,
   (veto s h).safe⟩

theorem fullChain (c : Bool) :
    let s := mixed c
    (Intact s 0 33 ∧ rejected c 0 33) ∧
    (Intact s 65 32 ∧ rejected c 65 32) ∧
    (Intact s 71 30 ∧ rejected c 71 30) ∧
    (Intact s 65 29 ∧ rejected c 65 29) ∧
    (Intact s 71 29 ∧ rejected c 71 29) ∧
    (Intact s 83 29 ∧ rejected c 83 29) ∧
    (Intact s (contact s) 29 ∧ rejected c (contact s) 29) := by
  obtain ⟨a,b,d,_⟩ := chain c
  obtain ⟨e,f,g⟩ := generated c
  obtain ⟨u,v,w,x,y,z,l⟩ := carriedEdits c
  exact ⟨⟨a,u⟩,⟨b,v⟩,⟨d,w⟩,⟨e,x⟩,⟨f,y⟩,⟨g,z⟩,⟨veto (mixed c) rfl,l⟩⟩

theorem ongoing (i : Nat) :
    simulation.Rel (current loop i) (run (start loop) (tick loop i)) ∧
    ¬Binary.Report (sender loop) [2,0] 1 i 0 ∧
    tick loop i<tick loop (i+1) ∧ Port.sample (start loop) i=true :=
  ⟨Rel.launch loop i (fun j _ => continued j),mt (rawAt loop i).mp (continued i).2,
    Binary.earlier (loaded loop) (w:=tape loop) rfl (fun j _ => (continued j).1)
        (by omega : i<i+1),cold loop rfl i⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
