import Rule30.FlareBobbinTwoSignal

/-! For any binary input with at most two ones, source exhaustion, moving FIFO exhaustion and the fixed alarm all agree. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Fast (Clock)

def halts (w : Word) :=
  Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w)

theorem countHigh (q : Digit) (w : Word) :
    (scan q w).ones.length=w.count true := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [scan,ForwardLoom.Bobbin.Fifo.pre,List.length_append,ih]
    cases b <;> simp [List.count_cons,Nat.add_comm]

theorem raw (w : Word) : halts w ↔ drains (scan 0 w) :=
  ForwardLoom.Bobbin.Fifo.halt w

theorem matched (s : Memory) (h : s.ones.length≤2) :
    init s.write (idOf s.ones)=s := by rw [init,complete _ h]

theorem result (n : Nat) (w : Word) (b : w.count true≤2) :
    let s := scan 0 w
    let j := idOf s.ones
    let x := (code n).row w
    let c := clock n s.write j
    x=c.x ∧ Port.Rest (run x 29) (site (n+1)) ∧
    (halts w ↔ stopped c) ∧ (halts w ↔ Column.detects x) ∧
    (halts w → Column.Heartbeat.breaks x (11*waits s.write j+83+26*n)) ∧
    (¬halts w → Rounds.Protected (run x 38) (n+2) 10 ∧ Column.Heartbeat.intact x) := by
  have l : (scan 0 w).ones.length≤2 := by rw [countHigh];exact b
  dsimp only
  rw [place n w l]
  let s := scan 0 w
  let j := idOf s.ones
  have h : halts w ↔ drains (init s.write j) := by rw [raw,matched s l]
  refine ⟨rfl,rest ..,h.trans (correspondence rfl),h.trans (fixed ..),
    fun p => breaks _ _ _ (h.mp p),?_⟩
  intro p
  have g := fun e => p (h.mpr e)
  exact ⟨shielded _ _ _ g,(Column.Heartbeat.exact_clock
    (socket n s.write j).rest.ready.armed).mpr (silent _ _ _ g)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two
