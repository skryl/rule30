import Rule30.WatchHeadSentryTransfer

/-! The receiver can be left running. A changed pin affects the local four-cell gate in one ordinary tick. The copy program keeps issuing commands indefinitely on the same input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

theorem rewrite (v : Bool) :
    (board v).x 44=v ∧ run (board v).x 3136 (44+3136)=(!v) := by
  refine ⟨?_,sender v⟩
  rw [placed,show (44:Int)=29+↑(15:Nat) by decide,loaded]
  cases v <;> decide +kernel

theorem currentGate (b : Bool) :
    (alarm true).fires (run (readout b) 1) ↔ b=true := by
  obtain ⟨z,a,e,h,_⟩ := (verified b).1
  rw [readout,←run_add,show 17233+1=20*861+14 by decide,run_add,h,detects a _ _ (by decide),e]
  simp [delay]

theorem pinGate (v b : Bool) :
    (alarm true).fires (run (trial (readout v) 29 b) 1) ↔ b=true := by
  have same (i : Int) (u : i≤28) :
      run (trial (readout v) 29 b) 1 i=run (readout b) 1 i := by
    apply light_cone
    intro j _ d
    rw [trial]
    split
    · subst j;exact (delivery b).symm
    exact clean v b j (by omega)
  rw [←currentGate b,bits,bits,same _ (by decide),same _ (by decide),same _ (by decide),
    same _ (by decide)]

theorem copies (n : Nat) :
    let m := board true
    ∃ t, m.Visit n t ∧ m.deck.row t=m.panelOf.deck (3*n) [true] := by
  let m := board true
  induction n with
  | zero =>
    exact ⟨0,.start,by rw [m.deck.zero];exact m.start.symm⟩
  | succ n ih =>
    obtain ⟨t,g,u⟩ := ih
    have x : m.move t (cost repeatOne (3*n) true []) := by
      rw [Mount.move,u,m.panelOf.move m.enabled]
    refine ⟨_,.more g x,?_⟩
    rw [m.deck.add,u,show 3*(n+1)=3*n+3 by omega]
    exact m.panelOf.result repeatOne _ true []

def code := encoding repeatOne (fun _ => 4) (fun _ => 15) (fun _ => 0x7e4a)

theorem launchRow (v : Bool) : code.row [v]=(board v).x := row ..

theorem localized (v : Bool) :
    Watched.alarm.eventually (code.row [v]) ↔
      Halts CTS.next target.marked (CTS.next (initial v)) := by
  rw [launchRow]
  exact (unedited v).2.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
