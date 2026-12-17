import Rule30.LampSpineWire

/-!
Each occurrence of the literal has two controls on the path.
The earlier one, eight ticks before the hit, suppresses the hit
when changed. The later one, on the hit row, suppresses the low
return. Both changes advance the next instruction by eight ticks.
-/
namespace Rule30.Quick.LampSpine
open LampLoop (alter)
open LampRelay (literal)
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

/-- The last data site before returning to the first register copy. -/
structure Hit (u : Row) (a : Int) : Prop where
  place : 3≤a ∧ a≤5
  low : alarm.fires (run u 7)
  copies : run u 8 1=false ∧ run u 8 2=false
  slow : ∀ t, 0<t → t≤16 → (Pace.clocked.fires (run u (1+t)) ↔ t=16)
  fast : LampLoop.Short (alter a u)

/-- Compare the real orbit with a fresh copy at the start of this
link. Only site a is changed on that copy. -/
structure Link (u : Row) (a b : Int) : Prop where
  bounds : a=1 ∨ 3≤a ∧ a≤9
  source : a=1 ↔ u 1=false
  target : b=1 ↔ literal.fires u
  changed : ∃ t, 0<t ∧ t<8 ∧ run u t b≠run u 8 b
  effect : run u 8 b≠run (alter a u) 8 b
  rejoin : ∃ y, Pace.Active y ∧ run (alter a u) 8=row y
  gate : (Quick.gate true).fires (run (alter a u) 7)
  current : literal.fires u → Hit u a
  coming : literal.fires (run u 8) →
    LampRail.Decision u ∧ ¬literal.fires (run (alter a u) 8) ∧
      Output (run (alter a u) 7) False

variable {x i j : Nat}

theorem hit (p : valid x i) (e : literal.fires (row x)) : Hit (row x) (site i) := by
  have h := p.correct.1
  have q := (LampRelay.decoded h).mp e
  have m := (LampNand.zero_iff _).mp q
  obtain ⟨l,r⟩ := p.data m
  have a : Pace.Active x := ⟨h,((Bool.and_eq_true _ _).mp m).1⟩
  have v := (marked h).mp e
  refine ⟨by unfold site;omega,(h.readout _).mpr ⟨rfl,m⟩,?_,?_,
    (LampLoop.restored h q _ (by unfold site;omega) (by unfold site;omega)).2⟩
  · rw [h.pass];exact ⟨v,h.next.1.trans v⟩
  have s : Pace.answer (Pace.input x)=false :=
    (Pace.read a).2.2.trans ((Pace.update a).symm.trans v)
  have c := (Pace.computes a).2.2.2.2.2
  rw [s] at c
  intro t lo hi
  rw [run_add]
  exact c t lo hi

theorem link (p : valid x i) (q : valid (Quick.next x) j)
    (f : (fresh x).testBit j=true)
    (a : (Quick.next x).testBit j≠(Quick.next (vary x i)).testBit j) :
    Link (row x) (site i) (site j) := by
  have h := p.correct.1
  have z := p.alternate.2
  obtain ⟨r,v⟩ := p.rejoin
  refine ⟨p.nonregister,p.onRegister,q.onRegister.trans (marked h).symm,?_,?_,
    ⟨_,z,v⟩,r,hit p,?_⟩
  · obtain ⟨t,l,d,k⟩ := seen f
    refine ⟨t,l,d,?_⟩
    rw [h.partial t (by omega),h.pass,site,row,right,right];exact k
  · rw [h.pass,v,site,row,right,right];exact a
  intro e
  rw [h.pass] at e
  have k := reject p q a e
  have d := LampRail.decision h ((LampNand.zero_iff _).mp ((LampRelay.decoded h.next).mp e))
  refine ⟨d,?_,(LampTwice.output r v z).iff ?_⟩
  · rw [v,LampRelay.decoded z.1,LampNand.zero_iff,done,k];decide
  rw [k];decide

end Rule30.Quick.LampSpine
