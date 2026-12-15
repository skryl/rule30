import Rule30.CompassGrowthCounterRacePairTagReturn

/-!
An actual append on each kind of positive suffix. On the live
branch an older item precedes the write. Change only the new
item at that instant and the third command stops writing. The
altered source consumes exactly its two physical successor items.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Stop (detector)

structure Feed (z : Row) : Prop where
  active : Loaded z true
  put_one : Waiting (step z) true
  older : middle (step z)=true
  pending : store (step z)=true
  consumed : run z 2 8=true
  comes_back : Cycle (run z 11)
  quiet : ¬detector.eventually z
  causal : ∀v,store (step (pointIn z v))=v ∧
    middle (step (pointIn z v))=true ∧ run (pointIn z v) 2 8=v

structure Block (z : Row) : Prop where
  one : store z=true
  zero : store (put z false)=false
  only : ∀i,i≠9 → put z false i=z i
  older : middle z=true ∧ middle (put z false)=true
  head : step z 8=true ∧ step (put z false) 8=false
  branch : At (state 1 [true,false]) (put z false)
  silent : ¬detector.eventually z
  alarm : Queue.Flare.first (put z false) 16
  column : reports (put z false) 12

variable {z : Row} {i : Int}

theorem Cycle.feed (a : Cycle z) : Feed z := by
  have g := a.hold.next.at_head
  exact ⟨a.hold,a.hold.next,g.1,g.2.1,g.2.2.1,a.again 1,a.safe,
    fun v => ⟨a.hold.write v,a.hold.follow v⟩⟩

theorem Cycle.block (a : Cycle z) : Block (step z) := by
  have f := a.feed
  have g := f.put_one.override false
  have q := launch a.marker
  refine ⟨f.pending,g.1,g.2.2.2,⟨f.older,g.2.1⟩,⟨f.consumed,g.2.2.1⟩,
    .erase g.2.1 g.2.2.1 q.alarm,?_,q.alarm,?_⟩
  · rintro ⟨t,h⟩
    exact a.safe ⟨1+t,by rw [run_add];exact h⟩
  refine ⟨⟨10,rfl,q.column (by decide),q.column (by decide),q.column (by decide)⟩,?_⟩
  rintro t l ⟨i,rfl,d⟩
  rw [triple,q.column (by omega),q.column (by omega),q.column (by omega)] at d
  exact (by decide +kernel : ∀u : Fin 10,
    ¬(sample u.val=true ∧ sample (u.val+1)=true ∧ sample (u.val+2)=true)) ⟨i,by omega⟩ d

theorem Block.terminal (a : Block z) :
    At (state 2 [false]) (run (put z false) 1) ∧
    At (state 0 []) (run (put z false) 10) ∧
    Halts CTS.next CTS.halted (state 1 [true,false]) := by
  have f := a.branch.advance (by intro h;contradiction)
  have g : At (state 2 [false]) (run (put z false) 1) := f.1
  have k := g.advance (by intro h;contradiction)
  rw [show 10=1+9 by decide,run_add]
  exact ⟨g,k.1,⟨2,rfl⟩⟩

theorem laps (n j : Nat) :
    let z := code.row (input n (some true))
    let c := 3*loops n+3*j
    let t := start n j
    Feed (run z t) ∧ Block (run z (t+1)) ∧
    At (source n (some true) c) (run z t) ∧
    At (source n (some true) (c+1)) (run z (t+1)) ∧
    At (source n (some true) (c+2)) (run z (t+2)) := by
  rw [encoded]
  dsimp only
  obtain ⟨u,v,w⟩ := cycles n j
  rw [u,v,w,show start n j+2=tap n j+1 by rw [tap_eq],←tap_eq]
  refine ⟨(running n j).feed,?_,.send n true j (by simp),.wait n true j (by simp),.live n j⟩
  rw [tap_eq,run]
  exact (running n j).block

private theorem last_two (a : At (state 0 [true]) z) :
    At (state 1 [true]) (step z) ∧ At (state 2 []) (run z 2) := by
  have g : At (state 1 [true]) (step z) := (a.advance (by intro h;contradiction)).1
  exact ⟨g,(g.advance (by intro h;contradiction)).1⟩

theorem singleton (n : Nat) :
    let z := cold n
    Loaded z false ∧ Waiting (step z) false ∧
    (∀v,store (step (pointIn z v))=v ∧ middle (step (pointIn z v))=v) ∧
    (∀v,middle (put (step z) v)=v) ∧
    At (state 0 [true]) z ∧ At (state 1 [true]) (step z) ∧
    At (state 2 []) (run z 2) ∧
    Queue.Flare.first z 28 := by
  have a := first n false
  have f : At (state 0 [true]) (cold n) := .send n false 0 (fun _ => rfl)
  obtain ⟨g,x⟩ := last_two f
  refine ⟨a,a.next,fun v => ⟨a.write v,(a.follow v).1⟩,
    fun v => (a.next.override v).2.1,f,g,x,?_⟩
  have r := long_first n
  rw [turn_start] at r
  rw [cold,seed,if_neg (by decide)]
  constructor
  · rw [←run_add];exact r.1
  intro t e
  rw [←run_add]
  exact r.2 _ (by omega)

theorem insert (n : Nat) (h : i=10 ∨ i=11) (j : Nat) :
    let z := cold n
    let u := raiseAt z i
    z i=false ∧ u i=true ∧ (∀r,r≠i → u r=z r) ∧ z 8=true ∧
    second z=false ∧ u 8=true ∧ second u=true ∧
    Queue.Flare.first z 28 ∧ ¬detector.eventually u ∧
    Feed (run u (11*j)) ∧ Block (run u (11*j+1)) := by
  obtain ⟨e,p,a⟩ := raised n h
  have b := first n false
  have f := a.again j
  exact ⟨e,if_pos rfl,p,b.head,b.other,a.hold.head,a.hold.other,
    (singleton n).2.2.2.2.2.2.2,a.safe,f.feed,f.block⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
