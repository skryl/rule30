import Rule30.PentaVeilRetained

/-! The direct and inverting stations keep all earlier reader taps
in a single trajectory when they are mounted at a singleton. Origin
is shifted only in space to express the reader in its own coordinates. -/
namespace Rule30.Penta.Veil.Past
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable (q : Panel) (s k r : Nat)

variable (polarity : Bool)

def shift :=
  if polarity then Pin.shift (time q r) (pos q k r)
  else Inverter.shift (time q r) (pos q k r)

def report :=
  if polarity then Pin.due (time q r) else Inverter.due (time q r)

def mounted :=
  if polarity then Pin.connect (q.stream s) (time q r) (pos q k r)
  else Inverter.connect (q.stream s) (time q r) (pos q k r)

def localRow := Beam.east (mounted q s k r polarity) (-(shift q k r polarity))

theorem retained : Retains q (q.stream s) (localRow q s k r polarity) k := by
  intro j l u
  have g : q.tap (rank k)≤q.tap (rank j) := by
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · exact Int.le_refl _
    exact Int.le_of_lt (q.decreasing (by unfold rank;omega))
  let z := q.tap (rank j)+↑(time q u)
  have b : pos q k r-↑(time q r)≤z-↑(time q u) := by unfold pos z;omega
  change run (localRow q s k r polarity) (time q u) z=run (q.stream s) (time q u) z
  rw [localRow,Beam.translate,show z - -shift q k r polarity=z+shift q k r polarity by omega]
  cases polarity <;> simp only [mounted,shift,contact,report,Bool.false_eq_true,if_false,if_true]
  · exact Inverter.original (q.stream s) (time q r) (pos q k r) (time q u) z b
  exact Pin.original (q.stream s) (time q r) (pos q k r) (time q u) z b

theorem observed :
    Column.detects (mounted q s k r polarity) ↔ contact q s k r=polarity := by
  cases polarity <;> simp only [mounted,shift,contact,report,Bool.false_eq_true,if_false,if_true]
  · exact Inverter.detects (q.stream s) (time q r) (pos q k r)
  exact Pin.detects (q.stream s) (time q r) (pos q k r)

theorem reports (u : Nat) :
    Column.Heartbeat.breaks (mounted q s k r polarity) u ↔
    contact q s k r=polarity ∧ report q r polarity=u := by
  cases polarity <;> simp only [mounted,shift,contact,report,Bool.false_eq_true,if_false,if_true]
  · exact Inverter.heard (q.stream s) (time q r) (pos q k r) u
  exact Pin.heard (q.stream s) (time q r) (pos q k r) u

variable {q : Panel} {s k i r : Nat} {d : Bool} {p : CTS.Program} {w : List Bool}

def atSlot (p : CTS.Program) (q : Panel) (w : List Bool) (s k : Nat) :=
  readAt (slotTime p q w s k)

theorem authentic (known : Loaded q w s) (h : line p w k≠[]) :
    contact q s k (atSlot p q w s k)=(line p w k).head?.getD false := by
  have e := read_phase p q w known k h
  rw [literal,(layout p q w known k (earlier_live p w k h)).1] at e
  exact e

theorem enough (known : Loaded q w s) (h : line p w k≠[]) (l : w.length≤k) :
    period k≤atSlot p q w s k := by
  have e := (certified p q w known k (earlier_live p w k h)).2
  obtain ⟨d,v,a⟩ := List.exists_cons_of_ne_nil h
  rw [atSlot,slotTime,e,a]
  exact size _ _ _ _ _ l

theorem replay (known : Loaded q w s) (h : line p w k=[d]) (l : i≤k) (r : Nat) :
    let y := localRow q s k r polarity
    opening p q y w.length i=slotTime p q w s i ∧
    head q y (opening p q y w.length i)=(line p w i).head?.getD false :=
  ⟨openings known h (retained q s k r polarity) l,liveRead known h (retained q s k r polarity) l⟩

theorem decision (known : Loaded q w s) (h : line p w k=[d]) :
    Column.detects (mounted q s k (atSlot p q w s k) polarity) ↔ d=polarity := by
  rw [observed,authentic known (by simp [h]),h];rfl

theorem signal (known : Loaded q w s) (h : line p w k=[d]) (u : Nat) :
    Column.Heartbeat.breaks (mounted q s k (atSlot p q w s k) polarity) u ↔
      d=polarity ∧ report q (atSlot p q w s k) polarity=u := by
  rw [reports,authentic known (by simp [h]),h];rfl

end Rule30.Penta.Veil.Past
