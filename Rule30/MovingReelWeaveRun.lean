import Rule30.MovingReelWeaveClock

/-!
Invariant after any number of successful renewals. The same four
detector sites are read on every tick since initialization.
-/
namespace Rule30.MovingReel.Weave
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (fires detector)
open Rotor.Front.Pair.Compass.Queue.Flare (first lit)
open Cancel.Feedback
open Cascade (Ready Spaced gap)
open Cascade.Division (Gate openAt HotTrial)

structure Live (z : Row) (n : Nat) (v : Data) (s : Nat) : Prop where
  room : openAt 0 s (firstSlot n)
  ready : Ready 0 s (slots n v) (run z s)
  dark : ∀t≤s,¬detector.fires (run z t)

variable {z : Row} {s n : Nat} {u v : Data} {c : Cell}

theorem beginRun (v : Data) : Live (seed v) 0 v (Cancel.meet 0) :=
  ⟨Cascade.Division.begin_at _,Cascade.install _ _ (planned v),
    fun _ h=>Cascade.safe _ (Nat.le_refl _) (Nat.le_refl _) h⟩

theorem Live.gate (a : Live z n (c::v) s) :
    Gate 0 s (firstSlot n) (slot n c) (slots (n+1) v) (run z s) :=
  ⟨a.room,(range _ _).1,a.ready⟩

theorem Live.before (a : Live z n (c::v) s) : s≤visit 0 (slot n c) :=
  Nat.le_trans (Nat.le_add_right _ _) (a.gate.roomFor a.gate.bound)

theorem Live.renew (a : Live z n (c::v) s) (h : c.1=c.2) :
    Live z (n+1) v (finish 0 (slot n c)) := by
  have b := a.before
  have e := a.gate.ready.tail b (spaced (nextRoom n c) v)
    ((readSlot n c).trans (by simp [h]))
  rw [←run_add,Cascade.gap_end b] at e
  refine ⟨nextRoom n c,e,?_⟩
  intro t l
  by_cases g : t≤s
  · exact a.dark t g
  have q := a.gate.safe (k:=t-s) (by unfold gap;omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at q
  exact q

theorem Live.reach (h : equal u=true) (a : Live z n (u++v) s) :
    ∃t,Live z (n+u.length) v t := by
  induction u generalizing n s with
  | nil => exact ⟨_,a⟩
  | cons c u ih =>
    rw [List.cons_append] at a
    simp only [equal,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.length_cons,show n+(u.length+1)=n+1+u.length by omega]
    exact ih h.2 (a.renew h.1)

theorem reached (h : equal u=true) (v : Data) :
    ∃s,Live (seed (u++v)) u.length v s := by
  simpa only [Nat.zero_add] using Live.reach h (beginRun (u++v))

theorem Live.pins (a : Live z n (c::v) s) :
    let w := run z (contact n c)
    w 4=decide (value c=3) ∧ w 5=true ∧ w 6=false ∧ w 7=true := by
  have p := a.gate.ready.pins a.before (Nat.le_refl _)
  simp only [Cascade.look,←run_add,Nat.add_sub_of_le a.before,decide_true,
    Bool.true_and,readSlot,contact,erased] at p ⊢
  exact p

theorem Live.exit (a : Live z n (c::v) s) (h : c.1≠c.2) :
    first z (request n) ∧ HotTrial (run z (contact n c)) := by
  have e := (readSlot n c).trans (decide_eq_true h)
  have p := a.gate.trial e
  rw [Cascade.Division.tickAt,←run_add,Nat.add_sub_of_le a.before] at p
  refine ⟨?_,p⟩
  have q : contact n c+20=request n := by
    unfold contact visit slot firstSlot Cancel.base request
    cases f : c.1 <;> cases g : c.2 <;> simp [f,g,Bool.toNat] at h ⊢ <;> omega
  rw [←q,contact,show visit 0 (slot n c)+20=s+(visit 0 (slot n c)-s+20) by
    have := a.before;omega]
  apply first.shift (a.gate.ready.hot a.before e)
  intro t l g
  exact a.dark _ (Nat.le_of_lt l) ((fires _).mpr g)

theorem hit (h : equal u=true) (d : c.1≠c.2) (v : Data) :
    first (seed (u++c::v)) (request u.length) ∧
      HotTrial (run (seed (u++c::v)) (contact u.length c)) := by
  obtain ⟨_,a⟩ := reached h (c::v)
  exact a.exit d

theorem quiet (h : equal u=true) : ¬detector.eventually (seed u) := by
  rw [correct,outcome,h];decide

end Rule30.MovingReel.Weave
