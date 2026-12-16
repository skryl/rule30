import Rule30.DoubleRelayBobbinTrackLatchJitterTape

/-! An observer can choose any retained date as its opening. All
subsequent comparisons use durations and observed valuations only. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Missing (valuation)
set_option Elab.async false

def elapsed (s : Bool) (g : Nat → Nat) (i j : Nat) := rebuilt s g j-rebuilt s g i

def span (s : Bool) (g : Nat → Nat) (i j : Nat) :=
  (valuation (state s g (j+1))-valuation (state s g (i+1)))/3

def poll (s : Bool) (g : Nat → Nat) (i j : Nat) :=
  opening s (elapsed s g i j) (span s g i j)

variable {P v : Word} {H : Prop} {p : CTS.Program} {w : Word}
variable {s : Bool} {r g f : Nat → Nat} {a e i j : Nat}

theorem duration (h : Valid s p r e f) (u : Accurate s p r e f g) (i j : Nat) :
    elapsed s g i j=f j-f i := by
  rw [elapsed,←reconstruct h u j,←reconstruct h u i,Nat.add_sub_add_left]

theorem spacing (h : Valid s p r e f) (u : Accurate s p r e f g) (i j : Nat) :
    span s g i j=r j-r i := by
  rw [span,learned h u,learned h u]
  unfold level
  omega

private theorem on_pair (live : ∀i,line p w i≠[]) (wide : ∀i,5≤(line p w i).length)
    (b : ∀i,r i<r (i+1)) (l : i<j) (s : Bool) (a e : Nat) :
    let f := dates s p w r a e
    Relation s (f j-f i) (r j-r i) (line p w (r i)) (line p w (r j)) := by
  have t : r i<r j := Nat.lt_of_lt_of_le (b i) (Missing.ordered b _ _ l)
  cases j with
  | zero => contradiction
  | succ j =>
    have z : i≤j := by omega
    dsimp only
    cases s
    · simp only [dates,Bool.false_eq_true,if_false,Jitter.interval p w b a e z,
        Relation,payment,bias,Nat.one_mul]
      rw [Nat.add_right_comm]
      exact Interval.gap live t e
    simp only [dates,if_true,Strobe.Cache.compare p w b a e z,
      Relation,payment,bias,(identifies live (wide _) t e).1]
    rw [Nat.add_right_comm]
    exact Strobe.gap live t e

variable (h : Emitter P v H) (b : ∀i,r i<r (i+1))
variable (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g)
include h b u

theorem related (l : i<j) :
    Relation s (elapsed s g i j) (r j-r i) (line (table P) (Weave.input v) (r i))
      (line (table P) (Weave.input v) (r j)) := by
  rw [duration (valid h b s a e) u]
  exact on_pair h.ongoing (Strobe.width h) b l s a e

theorem checked (l : i<j) :
    let x := line (table P) (Weave.input v) (r i)
    poll s g i j=if x.length<r j-r i then some x else none := by
  rw [poll,spacing (valid h b s a e) u]
  exact complete (related h b u l)

theorem delayed (i : Nat) :
    let x := line (table P) (Weave.input v) (r i)
    ∀j,i+x.length<j → poll s g i j=some x := by
  intro x j t
  have l : i<j := by omega
  have a := Strobe.Cache.distance b (Nat.le_of_lt l)
  rw [checked h b u l,if_pos (show x.length<r j-r i by omega)]

theorem follow (l : i<j) :
    let x := line (table P) (Weave.input v) (r i)
    count s x (elapsed s g i j)=r j-r i ∧
    advance s x (elapsed s g i j)=some (line (table P) (Weave.input v) (r j)) :=
  ⟨counted (related h b u l),advanced (related h b u l)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape
