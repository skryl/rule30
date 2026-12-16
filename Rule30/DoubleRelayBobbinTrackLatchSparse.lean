import Rule30.DoubleRelayBobbinTrackLatchParity
import Rule30.DoubleRelayBobbinTrackLatchWidth

/-! Timing-only decisions from an arbitrarily thinned stream of launch
pulses. Reading twenty intervals guarantees enough separation even
when the actual number of dropped pulses is unknown. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (starts)
set_option Elab.async false

def terminal (u : Word) := u.length<20 ∧ Shape.highs u=1
def test (u : Word) := decide (u.length<20 ∧ Shape.highs u=1)
def hit (d : Nat) := ∃u,terminal u ∧ Match d u
def received (p : CTS.Program) (w : Word) (r : Nat → Nat) (a e i : Nat) :=
  a+2^e*(starts p w (r i)-starts p w (r 0))
def report (f : Nat → Nat) (i : Nat) := hit (f (i+20)-f i)

variable {P v : Word} {H : Prop} {r : Nat → Nat}

theorem small (h : Emitter P v H) (k : Nat)
    (g : terminal (line (table P) (Weave.input v) k)) : H := by
  apply Classical.byContradiction
  intro n
  have b : 2≤Shape.highs (line (table P) (Weave.input v) k) := Width.ongoing h n k
  have := g.2
  omega

theorem eventual (h : Emitter P v H) (g : H) :
    ∃n,∀k,n≤k → terminal (line (table P) (Weave.input v) k) := by
  obtain ⟨j,d⟩ := h.stable g
  have b : iterateSource CTS.next (initial P v) j=seed P := (d 0).1
  refine ⟨j,?_⟩
  intro k l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  change terminal (iterateSource CTS.next (initial P v) (j+i)).tape
  rw [Code.plus,b]
  have a := Width.locked P i
  exact ⟨Nat.lt_succ_of_le a.2,a.1⟩

theorem grows (b : ∀i,r i<r (i+1)) (i j : Nat) : r i+j≤r (i+j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.lt_of_le_of_lt ih (b (i+j))

theorem interval (p : CTS.Program) (w : Word) (b : ∀i,r i<r (i+1)) (a e i j : Nat) :
    received p w r a e (i+j)-received p w r a e i =
      2^e*(starts p w (r (i+j))-starts p w (r i)) := by
  have x := Missing.ordered (TrackClock.startsLater p w) _ _ (Missing.ordered b 0 i (by omega))
  have y := Missing.ordered (TrackClock.startsLater p w) _ _
    (Missing.ordered b 0 (i+j) (by omega))
  rw [received,received,Nat.add_sub_add_left,←Nat.mul_sub]
  congr 1
  omega

theorem exact_hit (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i j : Nat)
    (l : 0<j) :
    hit (received (table P) (Weave.input v) r a e (i+j) -
        received (table P) (Weave.input v) r a e i) ↔
      r i+20≤r (i+j) ∧ terminal (line (table P) (Weave.input v) (r i)) := by
  rw [interval _ _ b]
  have d : r i<r (i+j) := Nat.lt_of_lt_of_le (by omega : r i<r i+j) (grows b i j)
  have c : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  constructor
  · rintro ⟨u,t,f⟩
    obtain ⟨z,y⟩ := (recover c d e t.1).mp f
    exact ⟨z,y.symm ▸ t⟩
  rintro ⟨z,t⟩
  exact ⟨_,t,(recover c d e t.1).mpr ⟨z,rfl⟩⟩

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    report (received (table P) (Weave.input v) r a e) i ↔
      terminal (line (table P) (Weave.input v) (r i)) := by
  rw [report,exact_hit h b _ _ _ _ (by decide),and_iff_right (grows b i 20)]

theorem persistent (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) :
    (∃n,∀i,n≤i → report (received (table P) (Weave.input v) r a e) i) ↔ H := by
  constructor
  · rintro ⟨n,d⟩
    exact small h _ ((detects h b a e n).mp (d n (Nat.le_refl _)))
  intro g
  obtain ⟨n,d⟩ := eventual h g
  refine ⟨n,fun i l => (detects h b a e i).mpr (d _ ?_)⟩
  have u := grows b 0 i
  rw [Nat.zero_add] at u
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
