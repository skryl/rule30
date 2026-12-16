import Rule30.DoubleRelayBobbinTrackLatchStrobe

/-! Receive only an arbitrary infinite subsequence of physical read
timestamps. The first retained date, time origin, number of missed
commands, and power-of-two change of clock units are all unknown. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (strobes)
open Interval (grows)
set_option Elab.async false

def hit (d : Nat) := ∃u,Interval.terminal u ∧ Match d u
def received (p : CTS.Program) (w : Word) (r : Nat → Nat) (a e i : Nat) :=
  a+2^e*(strobes p w (r i)-strobes p w (r 0))
def report (f : Nat → Nat) (i : Nat) := hit (f (i+20)-f i)

private theorem empty {p : CTS.Program} (i : Code.Position p) (v : Word)
    (h : Shape.highs v=0) : Code.emit i v=[] := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [show Shape.highs (b::v)=Shape.highs [b]+Shape.highs v from Shape.highs_add [b] v] at h
    cases b
    · exact ih _ (by omega)
    change 1+Shape.highs v=0 at h
    omega

theorem positive {p : CTS.Program} {w : Word} (h : ∀i,line p w i≠[]) (i : Nat) :
    0<Shape.highs (line p w i) := by
  apply Nat.pos_of_ne_zero
  intro g
  let x := iterateSource CTS.next (CTS.initial p w) i
  apply h (i+x.tape.length)
  change (iterateSource CTS.next (CTS.initial p w) (i+x.tape.length)).tape=[]
  rw [Code.plus,Code.cycle]
  exact empty _ _ g

variable {P v : Word} {H : Prop} {r : Nat → Nat}

theorem interval (p : CTS.Program) (w : Word) (b : ∀i,r i<r (i+1)) (a e i j : Nat) :
    received p w r a e (i+j)-received p w r a e i =
      2^e*(strobes p w (r (i+j))-strobes p w (r i)) := by
  have x := Missing.ordered (TrackClock.increases p w) _ _ (Missing.ordered b 0 i (by omega))
  have y := Missing.ordered (TrackClock.increases p w) _ _
    (Missing.ordered b 0 (i+j) (by omega))
  rw [received,received,Nat.add_sub_add_left,←Nat.mul_sub]
  congr 1
  omega

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    report (received (table P) (Weave.input v) r a e) i ↔
      Interval.terminal (line (table P) (Weave.input v) (r i)) := by
  have c : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  rw [report,interval _ _ b]
  constructor
  · rintro ⟨u,l,d⟩
    have p := (decoded c (grows b i 20) e l.1 (positive c _) (by rw [l.2];decide)).mp d
    exact p.symm ▸ l
  intro t
  exact ⟨_,t,(decoded c (grows b i 20) e t.1 (positive c _) (positive c _)).mpr rfl⟩

theorem persistent (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) :
    (∃n,∀i,n≤i → report (received (table P) (Weave.input v) r a e) i) ↔ H := by
  simp only [detects h b,←Interval.detects h b a e]
  exact Interval.persistent h b a e

theorem occurs (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) :
    (∃i,report (received (table P) (Weave.input v) r a e) i) ↔ H := by
  constructor
  · rintro ⟨i,d⟩
    exact Interval.small h _ ((detects h b a e i).mp d)
  intro g
  obtain ⟨n,d⟩ := (persistent h b a e).mpr g
  exact ⟨n,d n (Nat.le_refl _)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
