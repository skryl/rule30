import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetMatch
import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! A bound in actual Walker dates. Start at any point before or
during the terminal cycle. Allow any k whole highs to go missing. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
set_option Elab.async false

open HiddenTile.Ivy.Fifo (Word)
variable {p v : Word} {H : Prop} {lit : Bool} {g : Nat → Bool} {xs : List Nat}
    {d start i k : Nat}

theorem cycle (u : Duo.Tuned p) (h : Emitter p v H)
    (s : iterateSource CTS.next (initial p v) i=seed p) (lit : Bool) (d : Nat) :
    Match lit (Duo.pulses p v lit d) (Duo.mark p v lit d (i+20)) (Duo.mark p v lit d (i+34)) := by
  obtain ⟨e,z,y⟩ := Duo.terminal u h s lit d
  exact ⟨e,(Duo.shift_pair z).mpr y⟩

theorem cycles (u : Duo.Tuned p) (h : Emitter p v H)
    (s : ∀j,iterateSource CTS.next (initial p v) (i+40*j)=seed p)
    (first : start≤Duo.mark p v lit d (i+20)) (n : Nat) :
    Series lit (Duo.pulses p v lit d) start (n+1)
      (Duo.mark p v lit d (i+40*n+34)+1) := by
  induction n with
  | zero => exact Series.add .empty first (cycle u h (s 0) lit d)
  | succ n ih =>
    exact Series.add ih (Duo.growing h lit d (by omega)) (cycle u h (s (n+1)) lit d)

theorem deadline (u : Duo.Tuned p) (h : Emitter p v H)
    (feed : Feed (Duo.pulses p v lit d) g start xs) (budget : xs.length≤k)
    (s : iterateSource CTS.next (initial p v) i=seed p)
    (first : start≤Duo.mark p v lit d (i+20)) :
    ∀t,Duo.mark p v lit d (i+80*k+34)<t → alarm lit k g t=true := by
  have r (j : Nat) : iterateSource CTS.next (initial p v) (i+40*j)=seed p := by
    rw [Code.plus,s,Latch.cycle]
  have q := cycles u h r first (2*k)
  rw [show i+40*(2*k)+34=i+80*k+34 by omega] at q
  exact fun _ l => stable (feed.complete budget q (by omega)) l

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
open Budget (Feed Often Match alarm)
set_option Elab.async false

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    {lit : Bool} {g : Nat → Bool} {xs : List Nat} {d start k : Nat}

theorem often (lit : Bool) (d : Nat) (h : Halts (Two.step q) (Two.stopped q) s) :
    Often lit (Duo.pulses P (word q s) lit d) := by
  intro bound
  obtain ⟨a,b,l,r,u,v⟩ := (persists q s lit d bound).mpr h
  exact ⟨a,b,l,r,(Duo.shift_pair u).mpr v⟩

theorem safe_alarm (p : Feed (Duo.pulses P (word q s) lit d) g start xs)
    (budget : xs.length≤k) (t : Nat) (h : alarm lit k g t=true) :
    Halts (Two.step q) (Two.stopped q) s :=
  (pair q s lit d).mp (p.sound budget h)

theorem receiver (p : Feed (Duo.pulses P (word q s) lit d) g start xs)
    (budget : xs.length≤k) (bound : Nat) :
    (∃i,bound≤i ∧ ∀m,i≤m → alarm lit k g m=true) ↔ Halts (Two.step q) (Two.stopped q) s :=
  p.equivalent budget (often q s lit d) (pair q s lit d).mp bound

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
