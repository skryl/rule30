import Rule30.CopperForteRoute

/-! Both counter orders are carrying out the same phase-four write, with equal tape lengths, when contact occurs and when the two local verdicts diverge. The dates still come from a prepared width-dependent schedule. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Scale (initial)
open Repetition (Failed Broken)

private theorem test (q : Socket) (u : Word) :
    Failed (run (Chant.board q u)) 0 ↔ run (Chant.board q u) q.tick (Chant.port q)=true := by
  have p := Chant.panel q u
  rw [Chant.board,Copper.centered,Chant.base,Copper.inTime p (Copper.clean p.1 (Chant.reserved q)),
    Chant.trigger]
  exact (show ∀b : Bool,(!b)=false ↔ b=true by decide) _

private theorem broken (q : Socket) (u : Word)
    (e : run (Chant.board q u) q.tick (Chant.port q)=true) :
    Broken (run (Chant.board q u)) 0 (Chant.due q+1) := by
  have p := Chant.panel q u
  have v := Chant.trigger q u
  rw [e] at v
  have f := (Copper.announce p (Copper.clean p.1 (Chant.reserved q)) v).2
  simpa only [Broken,Chant.board,Copper.translate,Int.add_zero,Chant.base,Chant.due] using f


open Track.Mirror (tape)

theorem firstRise {x y : Nat} (h : x≤y) :
    Watched.Control.First (row x y) (Chant.due (rig x y)) := by
  rw [board]
  exact Chant.first (rig x y) (tape x y) ((joint x y).1.contact.trans (decide_eq_true h))

theorem silent {x y : Nat} (h : y<x) (t : Nat) :
    ¬Watched.alarm.fires (run (row x y) t) := by
  rw [board]
  exact Chant.silent (rig x y) (tape x y)
    ((joint x y).1.contact.trans (decide_eq_false (Nat.not_le.mpr h))) t

theorem firstMiss {x y : Nat} (h : x≤y) :
    Broken (run (row x y)) 0 (Chant.due (rig x y)+1) := by
  rw [board]
  exact broken (rig x y) (tape x y) ((joint x y).1.contact.trans (decide_eq_true h))

theorem heartbeat (x y : Nat) : Failed (run (row x y)) 0 ↔ x≤y := by
  rw [board,test,(joint x y).1.contact,Scale.bit,decide_eq_true_eq]

theorem always {x y : Nat} (h : y<x) (t : Nat) :
    run (row x y) (t+13) 0=run (row x y) t 0 :=
  Classical.byContradiction fun e => Nat.not_le.mpr h ((heartbeat x y).mp ⟨t,e⟩)

theorem alarm (x y : Nat) :
    Watched.alarm.eventually (row x y) ↔ x≤y := by
  constructor
  · rintro ⟨t,g⟩
    exact Nat.le_of_not_gt (fun h => silent h t g)
  exact fun h => ⟨_,(firstRise h).1⟩

theorem reports (x y : Nat) :
    Watched.alarm.eventually (code.row (Track.Latch.Script.tape Track.Mirror.program
      (Track.Mirror.start x y))) ↔ Track.Mirror.halts x y :=
  (alarm x y).trans (Track.Mirror.decides x y).symm

theorem recurrence (x y : Nat) :
    Failed (run (code.row (tape x y))) 0 ↔
      ∃j,∀i,Triple (initial x y) (j+i) ↔ i%40=0 :=
  (heartbeat x y).trans ((Track.Mirror.decides x y).symm.trans (Verse.cycles x y true).symm)

theorem periodic (x y : Nat) :
    Failed (run (code.row (tape x y))) 0 ↔
      ∃j,∀i,iterateSource CTS.next (initial x y) (j+40*i)=Track.Latch.seed Verse.P ∧
        Triple (initial x y) (j+40*i) := by
  have g := Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)
  constructor
  · exact fun e => g.stable ((Track.Mirror.decides x y).mpr ((heartbeat x y).mp e))
  rintro ⟨j,p⟩
  exact (heartbeat x y).mpr ((Track.Mirror.decides x y).mp (g.explicit.mp ⟨_,(p 0).2⟩))


theorem simultaneous (x y : Nat) :
    let q := rig x y
    let u := tape x y
    let i := q.command+7
    Composing (iterateSource CTS.next (initial x y) i) (length (min x y) (max x y)) ∧
    q.time u i<q.tick ∧ q.tick<Chant.due q ∧ Chant.due q+1<q.time u (i+1) ∧
    (x≤y → Watched.Control.First (row x y) (Chant.due q) ∧
      Broken (run (row x y)) 0 (Chant.due q+1)) ∧
    (y<x → ∀t,¬Watched.alarm.fires (run (row x y) t) ∧
      run (row x y) (t+13) 0=run (row x y) t 0) := by
  have p := (joint x y).2
  refine ⟨p.composing,p.post,?_,p.before,fun h => ⟨firstRise h,firstMiss h⟩,
    fun h t => ⟨silent h t,always h t⟩⟩
  exact Nat.lt_add_right _ (Nat.lt_succ_self (rig x y).tick)

end Rule30.Copper.Forte
