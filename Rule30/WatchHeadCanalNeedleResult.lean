import Rule30.WatchHeadCanalNeedleCarry
import Rule30.WatchHeadCanalNeedleSimulation

/-! One direct family. All seven inputs use the same western wall,
program bits, port and receiver. The only adjustable inputs are
three physical bits, including the length flag. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Watched.Control.Seven.Edge
open Sound
open Compass.Pulse (Word)

theorem result (w : Word) (h : w.length≤2) :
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

theorem fullChain :
    (Intact later 0 43 ∧ rejected 0 43) ∧
    (Intact later 82 41 ∧ rejected 82 41) ∧
    (Intact later 94 40 ∧ rejected 94 40) ∧
    (Intact later 82 36 ∧ rejected 82 36) ∧
    (Intact later 94 36 ∧ rejected 94 36) ∧
    (Intact later 118 36 ∧ rejected 118 36) := by
  obtain ⟨a,b,c,d⟩ := chain
  obtain ⟨e,f⟩ := generated
  obtain ⟨g,h,i,j,k,l⟩ := carriedEdits
  exact ⟨⟨a,g⟩,⟨b,h⟩,⟨c,i⟩,⟨e,j⟩,⟨f,k⟩,⟨d,l⟩⟩

private theorem lastBit {x : Row} {b : Bool} (h : face x=(false,false,true,b)) : x 0=b :=
  congrArg (fun x => x.2.2.2) h

theorem counterfactual :
    Seen .one 1 41 false true ∧ tick .one 1=42 ∧ Rings (start .one) ∧
    (∀t<649,¬alarmBit.fires (history .one 42 41 t)) ∧
    alarmBit.fires (history .one 42 41 649) ∧
    history .one 42 41 649 0≠history .one 42 41 636 0 := by
  obtain ⟨a,e,r⟩ := released
  refine ⟨falseHigh.1,by decide +kernel,forever .one rfl,?_,(alarmBit_iff _).mpr r,?_⟩
  · intro t l h
    exact ordinary t ((a t l).symm.trans ((alarmBit_iff _).mp h))
  have u : history .one 42 41 649 0=false := lastBit r
  have v : history .one 42 41 636 0=true := lastBit
    ((a 636 (by decide)).trans ((Sound.period 636).symm.trans e))
  rw [u,v];decide

theorem ongoing (i : Nat) :
    simulation.Rel (current .one i) (run (start .one) (tick .one i)) ∧
    ¬Binary.Report (sender .one) [2,0] 1 i 0 ∧
    tick .one i<tick .one (i+1) ∧ Port.sample (start .one) i=true :=
  ⟨Rel.launch .one i (fun j _ => continued j),mt (rawAt .one i).mp (continued i).2,
    Nat.mul_lt_mul_of_pos_left
      (Binary.earlier (loaded .one) (w:=tape .one) rfl (fun j _ => (continued j).1)
        (by omega : i<i+1)) (by decide),cold .one rfl i⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
