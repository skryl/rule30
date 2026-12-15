import Rule30.CompassGrowthCounterRaceCode

/-!
Two opposing inputs can extinguish one another. At a collision
the eight fixed sites starting at 6 read 10001001. Nothing higher
is required. Add the five short entry phases for this condition
to the existing period-eleven invariant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (Base Band bit shield fixed Fixed Valid)
open Center.Reverse (word short)
open Center (word_bit)
open Stop (detector)

def extra : Nat → Nat
  | 3 => 2^145+2^401
  | 4 => 2^250+2^506
  | 5 => 2^10+2^266
  | 6 => 2^26+2^282+2^410
  | 7 => 2^43+2^235+2^299+2^427
  | _ => 0

def limit (s : Nat) := shield s ||| extra s
def color (s : Nat) : Int := 18+39*↑s
def Held (z : Row) (s : Nat) := Band z 6 (color s) 9 (limit s)
abbrev compatible (j : Nat) :=
  Fixed 9 (color j) (limit j) (limit ((j+1)%11))

private theorem case0 : compatible 0 := by decide +kernel
private theorem case1 : compatible 1 := by decide +kernel
private theorem case2 : compatible 2 := by decide +kernel
private theorem case3 : compatible 3 := by decide +kernel
private theorem case4 : compatible 4 := by decide +kernel
private theorem case5 : compatible 5 := by decide +kernel
private theorem case6 : compatible 6 := by decide +kernel
private theorem case7 : compatible 7 := by decide +kernel
private theorem case8 : compatible 8 := by decide +kernel
private theorem case9 : compatible 9 := by decide +kernel
private theorem case10 : compatible 10 := by decide +kernel

theorem closed {i : Nat} (l : i<11) :
    Valid (color i) false 9 (limit i) (limit ((i+1)%11)) := by
  apply fixed (by decide)
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with
    e|e|e|e|e|e|e|e|e|e|e
  · rw [e];exact case0
  · rw [e];exact case1
  · rw [e];exact case2
  · rw [e];exact case3
  · rw [e];exact case4
  · rw [e];exact case5
  · rw [e];exact case6
  · rw [e];exact case7
  · rw [e];exact case8
  · rw [e];exact case9
  · rw [e];exact case10

variable {z : Row} {s : Nat}

theorem Held.tick (h : Held z s) (l : s<11) : Held (step z) ((s+1)%11) := by
  have f := Band.next h (closed l)
  rw [show Queue.Flare.back false=0 by rfl,Int.sub_zero,Int.sub_zero] at f
  apply f.phase
  unfold color
  omega

def stable (z : Row) := ∀ t,Held (run z t) ((3+t)%11)

theorem persist (h : Held z 3) : stable z := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,show (3+(t+1))%11=((3+t)%11+1)%11 by omega]
    exact Held.tick ih (by omega)

theorem quiet (h : stable z) : ¬detector.eventually z := by
  rintro ⟨t,q⟩
  exact (h t).1.quiet (by decide) (by unfold color;omega) ((Stop.fires _).mp q)

/-- The reference row at phase 3. -/
def ref (j : Int) := bit (129+j)
def port (p q : Bool) : Row := fun j =>
  if j=6 then p else if j=13 then q else ref j

theorem accept (h : ∀ j≤13,z j=port true true j) : stable z := by
  apply persist
  constructor
  · intro j l
    rw [h j (by omega),port,if_neg (by omega),if_neg (by omega),ref]
    apply Queue.Flare.same
    unfold color
    omega
  have e : word z 6 8=145 := by
    rw [Center.words_equal (x:=z) (y:=port true true) (b:=6)
      (fun i u => h _ (by omega))]
    decide +kernel
  have w : word z 6 9%256=145 := (Center.Reverse.crop z 6 8).trans e
  have f : ∀ v : Fin 512,v.val%256=145 → (limit 3).testBit v.val=true := by decide +kernel
  exact f ⟨word z 6 9,short z 6 9⟩ w

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
