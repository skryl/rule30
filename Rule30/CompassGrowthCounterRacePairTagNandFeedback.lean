import Rule30.CompassGrowthCounterRacePairTagNandTimeline

/-!
The full pair written by phase 1 reappears at the same receiver.
Change only its first item on any lap. Phase 1 still writes its
pair, now consumed on the next two commands. The second generated
one writes a final zero at the same site and the source empties.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Stop (detector)

structure Feed (z : Row) : Prop where
  pair : aWord z=[true,true]
  older : bWord (step z)=[true,false]
  generated : cWord (step z) (run z 2)=[false,true,true]
  back : aWord (run z 11)=[true,true]
  next : Cycle (run z 11)
  quiet : ¬detector.eventually z

structure Drop (z : Row) : Prop where
  one : z 8=true
  zero : pointIn z false 8=false
  only : ∀i,i≠8 → pointIn z false i=z i
  tape : aWord (pointIn z false)=[false,true]
  older : bWord (step (pointIn z false))=[true]
  generated : cWord (step (pointIn z false)) (run (pointIn z false) 2)=[true,true]
  firstRead : readC (run (pointIn z false) 2)=true
  secondRead : Last (run (pointIn z false) 11)
  done : At (cfg 2 []) (run (pointIn z false) 13)
  exactHit : first (pointIn z false) 13
  column : reports (pointIn z false) 13
  later : Queue.Flare.first (pointIn z false) 17

variable {z : Row}

theorem feed (c : Cycle z) : Feed z := by
  have g := gate_of c
  have e := g.fifo true
  rw [g.same] at e
  have m : Cycle (run z 11) := c.again 1
  have h := (gate_of m).fifo true
  rw [(gate_of m).same] at h
  exact ⟨e.1,e.2.1,e.2.2,h.1,m,c.safe⟩

theorem drop (c : Cycle z) : Drop z := by
  have g := gate_of c
  have f := g.fifo false
  exact ⟨g.loaded.head,(g.visible false).1,fun _ h => if_neg h,
    f.1,f.2.1,f.2.2,(g.nand false).2.1,last c,.empty (later g.stop (by decide)),
    changed_first c,g.flash,g.stop⟩

theorem Drop.steps (a : Drop z) :
    let r := run (pointIn z false)
    At (cfg 0 [true]) (r 11) ∧
    At (cfg 1 [false]) (r 12) ∧
    At (cfg 2 []) (r 13) ∧
    (∀v,step (pointIn (r 11) v) 8=(!v) ∧ readB (step (pointIn (r 11) v))=(!v)) := by
  have u : At (cfg 0 [true]) (run (pointIn z false) 11) :=
    .one a.secondRead (after_first a.later (by decide))
  have v := (u.advance (by intro h;contradiction)).1
  change At _ (run (run _ 11) 1) at v
  rw [←run_add] at v
  exact ⟨u,v,a.done,a.secondRead.write⟩

theorem laps (n j : Nat) :
    let t := tick n+11*j
    let r := run (code.row (input n true true))
    let c := 3*loops n+3*j
    source n true true c=cfg 0 (aWord (r t)) ∧
    source n true true (c+1)=cfg 1 (bWord (r (t+1))) ∧
    source n true true (c+2)=cfg 2 (cWord (r (t+1)) (r (t+2))) ∧
    Feed (r t) ∧ Drop (r t) := by
  rw [encoded]
  dsimp only
  have h : Cycle (run (field n true true) (tick n+11*j)) := by
    rw [run_add,arrives,(initial n true).same]
    exact ((initial n true).live rfl).again j
  have e := feed h
  obtain ⟨a,b,c⟩ := repeats n j
  rw [a,b,c,run_add _ (tick n+11*j) 1,run_add _ (tick n+11*j) 2]
  exact ⟨congrArg (cfg 0) e.pair.symm,congrArg (cfg 1) e.older.symm,
    congrArg (cfg 2) e.generated.symm,e,drop h⟩

theorem insert (n : Nat) {i : Int} (h : i=10 ∨ i=11) (j : Nat) :
    let u := panel n false
    let z := raiseAt u i
    u i=false ∧ z i=true ∧ (∀r,r≠i → z r=u r) ∧
    aWord u=[true,false] ∧ aWord z=[true,true] ∧
    Feed (run z (11*j)) ∧ Drop (run z (11*j)) := by
  obtain ⟨e,p,c⟩ := raised n h
  have f := (initial n false).fifo true
  rw [(initial n false).same] at f
  have m := c.again j
  exact ⟨e,if_pos rfl,p,f.1,(feed c).pair,feed m,drop m⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
