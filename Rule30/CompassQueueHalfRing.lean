import Rule30.CompassQueueHalfStream

/-!
On the Ring, take the first record, then every seventh record.
The observer reads one raw cell on ray +2 at those records.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half
namespace Dial
open HeadPilot (q live)
open Ring.Peak (crest gap following)
open Ring.Peak.Color (locus)
open Pulse (Word)

def read (x : Row) (t : Nat) := !(q.after x t 2)

def device (x : Row) : Device where
  start z := z=⟨0,read x 0⟩
  step a b := links (Ring.Peak.Link x) 7 a.time b.time ∧ b.lit=read x b.time

theorem physical (x : Row) (t : Nat) : read x t= !(run x (32*t) (2+↑(32*t:Nat))) := rfl

theorem oneCell (s t : Nat) :
    read (live s) t=decide (Ring.Peak.hue (live s) t≠0) := by
  rw [read,Ring.advance,HeadPilot.zero,Ring.Peak.color]
  simp

theorem records {s : Nat} (a : 0<s) : Stream (Ring.Peak.Link (live s)) s := by
  apply makeStream _ s (crest (live s)) (fun _ h => absurd h (Nat.not_lt_zero _))
  · exact fun _ h => (following a h).last
  intro t g u
  exact ⟨fun z => z.unique (following a g),by rintro rfl;exact following a g⟩

private theorem hop (j : Nat) (w : Word) {k a n : Nat}
    (h : k<4) (e : a=2^k*(2*n+1)) :
    tick (locus j w a)=locus j w (a+2^k) := by
  have z := (Ring.shape w).1
  rw [tick,locus,Ring.Peak.Color.factorScale j (by omega),Ring.Peak.Color.gapSmall w h e,
    ←Nat.mul_add,Nat.add_assoc,locus]

theorem one (j : Nat) (w : Word) :
    clock (Ring.launch j (true::false::w)) 1=Ring.launch (j+1) (false::w) := by
  rw [Ring.Peak.Color.low,←Ring.Peak.Color.high]
  exact hop j _ (k:=0) (n:=7) (by decide) (by rfl)

theorem zero (j : Nat) (w : Word) :
    clock (Ring.launch j (false::w)) 2=Ring.launch (j+1) w := by
  rw [Ring.Peak.Color.low,←Ring.Peak.Color.high]
  rw [clock,clock,clock]
  generalize w.head?=v
  rcases v with _|(_|_)
  · rw [hop j w (k:=0) (n:=5) (by decide) (by rfl)]
    exact hop j w (k:=2) (n:=1) (by decide) (by rfl)
  · rw [hop j w (k:=0) (n:=6) (by decide) (by rfl)]
    exact hop j w (k:=1) (n:=3) (by decide) (by rfl)
  rw [hop j w (k:=0) (n:=3) (by decide) (by rfl)]
  exact hop j w (k:=3) (n:=0) (by decide) (by rfl)

theorem seven (j n : Nat) :
    clock (Ring.launch j (tape (n+1))) 7=Ring.launch (j+4) (tape n) := by
  rw [tape,show 7=1+2+2+2 by decide,joinClock,joinClock,joinClock,one,zero,zero,zero]

def base (n : Nat) := Ring.launch 0 (tape n)

theorem suffix (n i : Nat) (a : i≤n) :
    clock (base n) (7*i)=Ring.launch (4*i) (tape (n-i)) := by
  induction i with
  | zero => simp [base,clock]
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,joinClock,ih (by omega),
      show n-i=n-(i+1)+1 by omega,seven]

def spot (x : Row) (s i : Nat) : Spot := ⟨date s (7*i),read x (date s (7*i))⟩

theorem reading (n i : Nat) (a : i≤n) :
    (spot (live (base n)) (base n) i).lit=true ↔ i<n := by
  simp only [spot,read,Ring.advance,elapsed,suffix n i a]
  rw [←Ring.row,Ring.empty]
  cases e : n-i with
  | zero => simp [tape];omega
  | succ j => simp [tape];omega

def line (n : Nat) : Line (device (live (base n))) n where
  pos := spot (live (base n)) (base n)
  origin z := by simp [device,spot,opening]
  light := reading n
  hop i _ z := by
    have a : 0<base n := Ring.Peak.start _
    cases z with
    | mk t b =>
      simp only [device,spot,(records a).take,Nat.mul_succ,Spot.mk.injEq]
      exact ⟨by rintro ⟨rfl,g⟩;exact ⟨rfl,g⟩,by rintro ⟨rfl,g⟩;exact ⟨rfl,g⟩⟩
  later i _ := later _ (by omega)

theorem correct (n : Nat) :
    report (device (Ring.code.row (tape n))) ↔
      Halts CTS.next target.marked (CTS.initial program (tape n)) := by
  rw [source,Ring.encoded,Ring.row]
  exact (line n).correct

end Dial
end Rule30.Rotor.Front.Pair.Compass.Queue.Half
