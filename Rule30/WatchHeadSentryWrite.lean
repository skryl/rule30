import Rule30.WatchHeadSentrySource

/-! A copy command writes the next input symbol on the stationary installation itself. The chosen physical cell distinguishes the new one from a zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def target : Plan.Target where
  prog := repeatOne
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;exact (show 1≤2 by decide)

def initial (v : Bool) := CTS.initial target.prog [v]

theorem generated (v : Bool) :
    (CTS.next (initial v)).tape=(if v then [true] else []) := by cases v <;> rfl

theorem mark (v : Bool) :
    Halts CTS.next target.marked (CTS.next (initial v)) ↔ v=true := by
  cases v with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨0,rfl,rfl⟩⟩
  | false =>
    constructor
    · rintro ⟨n,h⟩
      change target.marked (Siren.after (CTS.next (initial false)) n) at h
      rw [Siren.freeze (generated false)] at h
      exact False.elim (by have e : (none : Option Bool)=some true := h.2;contradiction)
    simp

theorem marked (v : Bool) :
    Halts CTS.next target.marked (initial v) ↔ v=true := by
  constructor
  · rintro ⟨n,g⟩
    cases n with
    | zero => exact Option.some.inj g.2
    | succ n => exact (mark v).mp ⟨n,g⟩
  intro e;subst v
  exact ⟨0,rfl,rfl⟩

theorem issued (v : Bool) :
    let m := board v
    let n : Nat := if v then 49 else 3
    m.Visit 1 n ∧ m.deck.row n=m.panelOf.deck 3 (CTS.next (initial v)).tape := by
  let m := board v
  have e : m.deck.row 0=m.panelOf.deck 0 [v] := by rw [m.deck.zero,m.start]
  have z : m.move 0 (cost repeatOne 0 v []) := by
    rw [Mount.move,e,m.panelOf.move m.enabled]
  have u : m.deck.row (0+cost repeatOne 0 v [])=
      m.panelOf.deck 3 ([]++production repeatOne 0 v) := by
    rw [m.deck.add,e]
    exact m.panelOf.result ..
  have a := Mount.Visit.more (m:=m) .start z
  cases v <;> exact ⟨a,u⟩

theorem locus (v : Bool) :
    Mount.time (p:=repeatOne) 49=3136 ∧ (board v).site 4 49=3180 := by
  have p : Mount.time (p:=repeatOne) 49=3136 := by rw [Mount.time,pace]
  refine ⟨p,?_⟩
  rw [Mount.site,p,(located v).1,(located v).2]
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sender (v : Bool) : run (board v).x 3136 3180=(!v) := by
  let m := board v
  have p := m.deck.preserved 49 (q.tap 4) (Int.le_refl _)
  rw [m.strobe] at p
  change run m.x (q.P*49) (m.d+q.tap 4+↑(q.P*49:Nat))=q.stream (launch 0 [v]+49) (q.tap 4) at p
  rw [pace,tapFour,show m.d=63 from (located v).1] at p
  rw [show run (board v).x 3136 3180=q.stream (launch 0 [v]+49) (-19+↑(0:Nat)) from p,
    streamBit]
  cases v <;> decide +kernel

theorem contrast :
    let m := board true
    Rightmost (m.deck.row 49) (m.panelOf.deck 3 [false]) (-19) := by
  let m := board true
  have z : m.deck.row 49=m.panelOf.deck 3 [true] := (issued true).2
  have v := m.panelOf.front 40 4
  rw [Mount.panelOf,sameTap,(located true).2] at v
  dsimp only
  rw [z]
  exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
