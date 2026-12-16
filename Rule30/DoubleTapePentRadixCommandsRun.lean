import Rule30.DoubleTapePentRadixCommandsTurn

/-! The three program bits come from the preceding three writes.
Prior changes may replace all eight words, with one fixed suffix in
each slot independent of the changed word. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Seven (Script saved)
open Hub (first second third)
open Three (word)

def stream (p : Script) : Station.Program := fun n => control (p n)
def Ready (x : Row) (p : Script) (n : Nat) (i : Value) :=
  Station.Ready x (stream p) n i
def IssuedScan (x : Row) (p : Script) (n : Nat) (a b c : Bool) :=
  Scan x (p n) (Station.deck (stream p) (n+1)) a b c

variable {x : Row} {p : Script} {n : Nat} {i : Value}

theorem Ready.round (g : Ready x p n i) :
    Round x i (p n) (Station.deck (stream p) (n+1)) := by
  have h := Station.Ready.round (p:=stream p) (n:=n) (x:=x) (i:=i) g
  rw [show stream p n=control (p n) by rfl] at h
  exact h

theorem Ready.next (g : Ready x p n i) :
    Ready (run x period) p (n+1) (Seven.update (p n) i) := Station.Ready.advance g

theorem Ready.scan (g : Ready x p n i) : IssuedScan x p n (first i) (second i) (third i) :=
  g.round.scan

theorem Ready.output (g : Ready x p n i) :
    run x 65778 1742=first (Seven.update (p n) i) ∧
    run x 67104 1130=second (Seven.update (p n) i) ∧
    run x 68430 518=third (Seven.update (p n) i) := by
  have h := g.round.output.pins
  rwa [Seven.Display,←run_add,←run_add] at h

theorem Ready.relay (g : Ready x p n i) :
    IssuedScan (run x period) p (n+1) (run x 65778 1742) (run x 67104 1130) (run x 68430 518) := by
  rw [g.output.1,g.output.2.1,g.output.2.2]
  exact g.next.scan

theorem Ready.link (g : Ready x p n i) :
    run x 65778 1742=run x (period+60489) 4175 ∧
    run x 67104 1130=run x (period+61815) 3563 ∧
    run x 68430 518=run x (period+63141) 2951 := by
  rw [run_add,run_add,run_add]
  have h := g.relay
  exact ⟨h.one.bit.symm,h.two.bit.symm,h.three.bit.symm⟩

theorem Ready.save (g : Ready x p n i) (a b c : Bool) :
    Ready (saved x a b c) p (n+1) (word (Seven.update (p n) i) a b c) :=
  Seven.Released.close (g.round.output.write a b c)

theorem Ready.written (g : Ready x p n i) (a b c : Bool) :
    IssuedScan (saved x a b c) p (n+1) a b c := by
  have h := (g.save a b c).scan
  obtain ⟨s,t,u⟩ := Three.word_digits (Seven.update (p n) i) a b c
  rwa [s,t,u] at h

theorem Ready.branch (g : Ready x p n i) (b : Bool) :
    let r := Seven.switched x b
    let j := Seven.result (p n) i b
    Seven.Display (run r 1326) 1742 j ∧ Ready (run r 5085) p (n+1) j ∧
      IssuedScan (run r 5085) p (n+1) (first j) (second j) (third j) := by
  have h : Ready (run (Seven.switched x b) 5085) p (n+1) (Seven.result (p n) i b) :=
    g.round.branch.commit b
  exact ⟨(g.round.branch.select b).pins,h,h.scan⟩

end Rule30.HiddenTile.Holly.Home.Radix.Commands
