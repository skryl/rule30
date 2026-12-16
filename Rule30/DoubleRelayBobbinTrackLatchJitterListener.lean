import Rule30.DoubleRelayBobbinTrackLatchJitterCarryRun
import Rule30.DoubleRelayBobbinTrackLatchJitterAdjacentOrigin

/-! The streaming listener keeps one nonnegative integer and a finite
memory admitting a 69-bit code. Only the mode and the incoming noisy
date are read at each step. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Listener
open HiddenTile.Ivy.Fifo (Word)
open Missing (valuation)
set_option Elab.async false

abbrev State := Nat × Carry.Memory

def start (s : Bool) (t : Nat) : State := (pack (281+s.toNat) t,none)

def step (s : Bool) (x : State) (t : Nat) : State × Bool :=
  let y := update s x.1 t
  let w := Carry.append (valuation x.1) (valuation y) (measure x.1 t) x.2
  let z := Carry.decisions s (Carry.odd w)
  ((y,if z.2 then none else some w),z.1)

def run (s : Bool) (g : Nat → Nat) : Nat → State
  | 0 => start s (g 0)
  | i+1 => (step s (run s g i) (g (i+1))).1

def hits (s : Bool) (g : Nat → Nat) (i : Nat) :=
  (step s (run s g i) (g (i+1))).2

theorem synchronized (s : Bool) (g : Nat → Nat) (i : Nat) :
    run s g i=(state s g i,Carry.memory s g i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih];rfl

variable {s : Bool} {r g : Nat → Nat} {e a n : Nat}
variable {P v : Word} {H : Prop}

theorem exact (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g) :
    let f := dates s (table P) (Weave.input v) r a e
    hits s g=if s then Strobe.Guard.hits f else Interval.Cache.hits f := by
  funext i
  have d : hits s g i=Carry.hits s g i := by rw [hits,synchronized];rfl
  rw [d,Carry.equivalent (valid h b s a e) u]
  cases s <;> rfl

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g)
    (m : Nat) : (∃i,m≤i ∧ hits s g i=true) ↔ H := by
  rw [exact h b u]
  cases s
  · exact Interval.Cache.detects h b a e m
  exact Strobe.Guard.detects h b a e m

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g) (x : H) :
    ∃m,∀i,m≤i → ∃k,i≤k ∧ k<i+20 ∧ hits s g k=true := by
  rw [exact h b u]
  cases s
  · exact Interval.Cache.windows h b a e x
  exact Strobe.Guard.windows h b a e x

variable (q : Fin n → Two.Instr (Fin n)) (x : Two.Config (Fin n))

theorem literal (b : ∀i,r i<r (i+1)) (z : Origin.Observed q x r a e g) (m : Nat) :
    (∃i,m≤i ∧ hits true g i=true) ↔ Halts (Two.step q) (Two.stopped q) x :=
  detects (Script.correct q x) b (Origin.calibrated q x z) m

theorem raw (b : ∀i,r i<r (i+1))
    (z : ∀i,Close (Origin.radius q x r 0 i) (TrackOrigin.literalClock q x (r i)) (g i)) (m : Nat) :
    (∃i,m≤i ∧ hits true g i=true) ↔ Halts (Two.step q) (Two.stopped q) x :=
  literal q x b (Origin.raw q x b z) m

theorem waiting (b : ∀i,r i<r (i+1)) (z : Origin.Observed q x r a e g)
    (t : Halts (Two.step q) (Two.stopped q) x) :
    ∃m,∀i,m≤i → ∃k,i≤k ∧ k<i+20 ∧ hits true g k=true :=
  windows (Script.correct q x) b (Origin.calibrated q x z) t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Listener
