import Rule30.CopperVerseWire
import Rule30.DoubleRelayBobbinTrackLatchPattern

/-! One fixed stationary test distinguishes eventual 40-command recurrence on the two genuine compiled Mirror starts at each scale. It reports an earlier seek decision, without waiting for those terminal cycles. -/
namespace Rule30.Copper.Verse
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

def recurring (a b : Nat) (v : Bool) := ∃j,∀i,Triple (root a b v) (j+i) ↔ i%40=0

theorem cycles (a b : Nat) (v : Bool) : recurring a b v ↔ halts a b v := by
  have g := interpret a b v
  constructor
  · rintro ⟨j,u⟩
    exact g.explicit.mp ⟨_,(u 0).mpr rfl⟩
  intro h
  obtain ⟨j,l⟩ := g.stable h
  have w : iterateSource CTS.next (root a b v) j=Track.Latch.seed P := by
    simpa only [Nat.mul_zero,Nat.add_zero] using (l 0).1
  refine ⟨j,?_⟩
  intro i
  rw [Triple,High,High,High,Nat.add_assoc j i,Nat.add_assoc j i 20,
    plus _ j i,plus _ j (i+10),plus _ j (i+20),w]
  exact Track.Latch.triple_iff P i

private theorem transfer {p : CTS.Program} (x : CTS.Config p) (v : Bool) (j : Fin p.size)
    (r : x.tape.head?=some v) (g : x.phase.val=j.val) :
    ∃w,x.tape=v::w ∧ (CTS.next x).tape=if v then w++p.rules j else w := by
  obtain ⟨w,l⟩ := List.head?_eq_some_iff.mp r
  refine ⟨w,l,?_⟩
  have u : x.phase=j := Fin.ext g
  rw [CTS.next,l]
  change (if v then w++p.rules x.phase else w)=_
  rw [u]

variable {a b : Nat} (h : a<b) (v : Bool)
theorem common (a b : Nat) (v w : Bool) {t : Nat}
    (g : t≤(rig a b).tick+1) {i : Int} (f : i≤41) :
    run (row a b v) t i=run (row a b w) t i :=
  Chant.prior (rig a b) (tape a b v) (tape a b w) g f

include h
theorem writes :
    ∃w,(step a b v).tape=v::w ∧
      (CTS.next (step a b v)).tape=
        if v then w++machine.rules ⟨5,by change 5<8;decide⟩ else w :=
  transfer (p:=machine) (step a b v) v ⟨5,by change 5<8;decide⟩ (decision h v).2 (decision h v).1

theorem stops : halts a b v ↔ v=true := by
  rw [halts,Track.Mirror.decides]
  cases v
  · exact iff_of_false (Nat.not_le.mpr h) Bool.false_ne_true
  exact iff_of_true (Nat.le_of_lt h) rfl

theorem first : Watched.Control.First (row a b true) (Chant.due (rig a b)) :=
  Chant.first (rig a b) (tape a b true) (contact h true)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (row a b false) t) :=
  Chant.silent (rig a b) (tape a b false) (contact h false) t

theorem fails :
    Broken (run (row a b true)) 0 (Chant.due (rig a b)+1) :=
  broken (rig a b) (tape a b true) (contact h true)

theorem heartbeat : Failed (run (row a b v)) 0 ↔ v=true :=
  (test (rig a b) (tape a b v)).trans (iff_of_eq (congrArg (·=true) (contact h v)))

theorem receiver :
    Watched.alarm.eventually (Unison.reset (rig a b) (tape a b v)) ↔ v=false :=
  (Unison.receiver (rig a b) (tape a b v)).trans (iff_of_eq (congrArg (·=false) (contact h v)))

theorem detects :
    Failed (run ((code a b).row (tape a b v))) 0 ↔ recurring a b v := by
  rw [installed,heartbeat h,cycles,stops h]

theorem exactHalt :
    Watched.alarm.eventually ((code a b).row (tape a b v)) ↔ halts a b v := by
  rw [installed,stops h]
  cases v
  · exact iff_of_false (fun ⟨t,e⟩ => never h t e) (by decide)
  exact iff_of_true ⟨_,(first h).1⟩ rfl

end Rule30.Copper.Verse
