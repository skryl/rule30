import Rule30.LampStopStationInstant

/-! Read the complete queue at every visit, including both
recurrent occupancies after arbitrarily many appends. -/
namespace Rule30.LampStop.Station.Instant
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Cadence
open Quick.Stop.Free.Port.Triplet (Word Cfg before)
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private theorem signals : ∀ i : Fin (state false).size, ∀ q : Fin 8,
    let z := (state false).get i.val+34359738368*q.val
    (forward z 3).testBit 20=false ∧ (forward z 3).testBit 21=true ∧
    (forward z 8).testBit 20=true ∧ (forward z 8).testBit 21=decide (sample z=79) ∧
    (forward z 8).testBit 22=true ∧ (forward z 8).testBit 27=decide (sample z=42) := by
  decide +kernel

variable {x : Row} {j : Nat} {a b c d : Bool}

private theorem tail (r : Cadence.Loop x b) :
    run x 3 21=false ∧ run x 3 22=true ∧ run x 8 21=true ∧
    run x 8 22=b ∧ run x 8 23=true ∧ run x 8 28=(!b) := by
  obtain ⟨z,v,l⟩ := Upper.witness x 38
  obtain ⟨i,m⟩ := r.1.2
  change low x%2^35=_ at m
  rw [v.equal (by decide) (by decide)] at m
  have t := signals i ⟨z/34359738368,by omega⟩
  dsimp only at t
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega,←v.read (by decide),r.2] at t
  have u := forward_pin r.1.primed v 3 (by decide)
  have w := forward_pin r.1.primed v 8 (by decide)
  exact ⟨(u 20 (by decide)).trans t.1,(u 21 (by decide)).trans t.2.1,
    (w 20 (by decide)).trans t.2.2.1,
    (w 21 (by decide)).trans (t.2.2.2.1.trans (by cases b <;> decide)),
    (w 22 (by decide)).trans t.2.2.2.2.1,
    (w 27 (by decide)).trans (t.2.2.2.2.2.trans (by cases b <;> decide))⟩

theorem perpetual (r : Cadence.Loop x b) (p : Bool) :
    reads (observe (port (cyclicState p b) x)) p (codeword p b) := by
  have v := tail r
  have u := r.pins
  rw [port,(transition p b).2.2.1]
  cases p <;> cases b <;>
    simp [observe,reads,codeword,Pins.halt,Pins.odd,Pins.tape,Pins.firstOdd,
      pair,Cadence.offset,u.1.1,u.1.2,u.2.1,u.2.2,v.1,v.2.1,v.2.2.1,v.2.2.2.1,
      v.2.2.2.2.1,v.2.2.2.2.2]

theorem endOfPrefix {s : Cfg} {n : Nat} (r : Rel n s x)
    (u : before s j) (l : n≤j) (g : ¬CTS.halted (iterateSource CTS.next s j)) :
    let y := iterateSource CTS.next s j
    reads (observe (port y (run x (22*j)))) (phase y) y.tape := by
  have pad : Rel j s x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    clear g u l
    induction k with
    | zero => exact r
    | succ k ih => exact ih.extend
  have q := strip pad u
  dsimp only
  generalize e : iterateSource CTS.next s j=y at q g ⊢
  cases q with
  | done d => contradiction
  | loop p v =>
    rw [(transition p _).2.2.1]
    exact perpetual v p

/-- This single decoder has no clock input. It covers the entire
finite transient and the infinite ordinary execution, when live. -/
theorem correct (u : before (Cadence.start [a,b,c,d]) j) :
    reads (observe (Plane.contact a b c d j)) (decide (j%2=1))
      (stateAt [a,b,c,d] j).tape := by
  by_cases l : j<6
  · exact transient u l
  have r := Plane.load a b c d
  have g := active u (by omega)
  have w := Plane.live u
  have q := endOfPrefix r w (by omega) (fun h => never g true true ⟨j,h⟩)
  have m := Independent.locate r.extend.extend.extend w
  rw [Plane.contact,m.1,←m.2,Plane.agree a b c d (by omega)]
  exact q

theorem stopped (u : before (Cadence.start [a,b,c,d]) j) :
    (observe (Plane.contact a b c d j)).halt=true ↔ CTS.halted (stateAt [a,b,c,d] j) := by
  rw [(correct u).2.2,decide_eq_true_eq]
  rfl

/-- Head selection, conditional write, contact time and FIFO update
all follow from the current readings alone. -/
theorem execute (u : before (Cadence.start [a,b,c,d]) (j+1)) :
    let y := Plane.contact a b c d j
    let p := observe y
    let v := stateAt [a,b,c,d] j
    p.halt=false ∧ p.head=v.tape.headD false ∧ p.write=Triplet.writing v ∧
    run y p.wait=Plane.contact a b c d (j+1) ∧
    (observe (run y p.wait)).tape=p.tape.tail ++ if p.write then [false,true] else [] := by
  have h : before (Cadence.start [a,b,c,d]) j := fun i l => u i (by omega)
  have r := correct h
  have m := r.1.trans (Plane.inspect h).2.symm
  obtain ⟨a1,a2,a3⟩ := Plane.progress u
  have q : (observe (Plane.contact a b c d j)).write=Triplet.writing (stateAt [a,b,c,d] j) := by
    rw [Pins.write,m];exact a2
  have f : run (Plane.contact a b c d j) (observe (Plane.contact a b c d j)).wait=
      Plane.contact a b c d (j+1) := by
    rw [Pins.wait,m];exact a3
  refine ⟨Bool.eq_false_iff.mpr (mt (stopped h).mp (u _ (by omega))),?_,q,f,?_⟩
  · rw [Pins.head,m];exact a1
  rw [f,q,(correct u).2.1,r.2.1,stateAt,stateAt,advanceState]
  exact source (u j (by omega))

end Rule30.LampStop.Station.Instant
