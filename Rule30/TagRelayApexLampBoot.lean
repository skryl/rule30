import Rule30.TagRelayApexLampDetect
import Rule30.TagRelayApexPinRetryTag

/-! Six steps of the ε, ε, 011 tag machine, then an ordinary turn
before the selection table. The turn moves every possible tag result
away from the alarm phase, even when the queue has already emptied. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Live
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
open Retry.Live (commands)
open Serial (Edits)
set_option Elab.async false

def select (i : Nibble) := label (Retry.source (decide (i=11)))
def control := (Bridge.compile select).tape (tape 0)
def mask := (Apex.command 0).tape control
def west := Sequence.lay (commands 6) mask
def board (i : Nibble) := place west i
def turnAt (i : Nibble) := turn 0 (Tag.position i 6)
def source (x : Row) := run x 662650
def showAt (k : Nat) := 662650+date k

def runWith (x : Row) (e : Edits) (t : Nat) :=
  if t<662650 then run x t else trace (source x) e (t-662650)

theorem formula (k : Nat) : showAt k=5542390+2709795*k := by unfold showAt date;omega

theorem ordinary (x : Row) : runWith x Serial.quiet=run x := by
  funext t
  unfold runWith
  split
  · rfl
  rw [raw,source,←run_add,show 662650+(t-662650)=t by omega]

theorem later (x : Row) (e : Edits) (t : Nat) :
    runWith x e (662650+t)=trace (source x) e t := by
  rw [runWith,if_neg (by omega),Nat.add_sub_cancel_left]

theorem supplied (i : Nibble) : Ready (board i) west i := placed _ _

theorem same (i j : Nibble) (k : Int) (h : k<0) : board i k=board j k :=
  ((supplied i).base _ h).trans ((supplied j).base _ h).symm

theorem size (n : Nat) : Sequence.size (commands n)=17380*n :=
  (Stream.clock_eq Tag.program n).symm.trans (Tag.clock n)

theorem eval (i : Nibble) (n : Nat) :
    Sequence.eval (commands n) i=Tag.position i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : commands (n+1)=commands n++[Tag.program n] := by
      rw [Retry.Live.commands,Stream.take_add]
      simp [Retry.Live.commands,Stream.take]
    rw [h,Sequence.eval_append,ih,Tag.next]
    rfl

theorem guarded (i : Nibble) :
    turnAt i≠5 ∧ select (turnAt i)=label (Retry.source (Retry.Live.result i)) := by decide +revert +kernel

variable {x y : Row} {i : Nibble} {b : Bool}

theorem entered (g : Ready x west i) :
    Ready (run x 120972) control (turnAt i) := by
  have a := Sequence.send (cs:=commands 6) (y:=mask) g
  rw [size,eval] at a
  have z := (Apex.command 0).send (y:=control) a
  rw [←run_add] at z
  exact z

theorem connected (g : Ready x west i) :
    Prepared (source x) (Retry.Live.result i) := by
  have u := Bridge.update select (y:=tape 0) (entered g)
  rw [←run_add,(guarded i).2] at u
  exact u

/-- Both preceding pieces fit the blank margin at the next launch.
The first 120972 ticks are arbitrary, so this covers the live append
intervention as well as ordinary tag evolution. -/
theorem no_early {r : Nat → Row} {e : Edits} {t : Nat}
    (g : Ready y control i) (z : i≠5)
    (a : ∀j,j<541678 → r (120972+j)=run y j)
    (h : Prepared x b) (q : ∀j,r (662650+j)=trace x e j)
    (dense : Bool) (l : t<662650) : ¬test r dense t := by
  have w : Beacon.Long.Frame Beacon.Long.count y 541678 i :=
    Beacon.Long.complete select (y:=tape 0) g
  intro u
  by_cases m : t<120972
  · apply gap u m (by omega)
    intro j v p
    rw [a _ (by omega)]
    exact w.blank _ v p
  obtain ⟨d,f,v,p,c⟩ := w
  have first : 149078≤d+1 := f
  have last : 541678+5≤d+146940 := p
  have start : blank r (120972+541678) := by
    intro j v p
    rw [show 120972+541678=662650 by decide,q]
    simpa only [Nat.mul_zero,Nat.zero_add] using silence h e 0 _ v p
  have tone (j : Nat) (l : j≤d) :
      r (120972+j) sensor=Fixed.tone i j := by rw [a _ (by omega),c _ l]
  have k := window tone start first last dense (t:=t-120972) (by omega)
  rw [show 120972+(t-120972)=t by omega] at k
  exact z (k.mp u).1

theorem listen {r : Nat → Row} {e : Edits}
    (g : Ready y control i) (z : i≠5)
    (a : ∀j,j<541678 → r (120972+j)=run y j)
    (h : Prepared x b) (q : ∀j,r (662650+j)=trace x e j)
    (dense : Bool) (t : Nat) :
    test r dense t ↔ ∃k,t=showAt k ∧ Retry.fired b e=true ∧
      Retry.block (Retry.delivered x e) (k+1)=Retry.flag := by
  by_cases m : t<662650
  · refine iff_of_false (no_early g z a h q _ m) ?_
    rintro ⟨k,v,_⟩
    unfold showAt at v
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
  rw [shift q,detects h]
  simp only [showAt,Nat.add_left_cancel_iff]

theorem reports (g : Ready x west i) (e : Edits) (dense : Bool) (t : Nat) :
    test (runWith x e) dense t ↔ ∃k,t=showAt k ∧ Retry.fired (Retry.Live.result i) e=true ∧
      Retry.block (Retry.delivered (source x) e) (k+1)=Retry.flag :=
  listen (entered g) (guarded i).1
    (by intro j h;rw [runWith,if_pos (by omega),run_add])
    (connected g) (later x e) _ _

end Rule30.TagRelay.Apex.Pin.Lamp.Live
