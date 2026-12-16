import Rule30.CopperChordKey
import Rule30.CopperGuardMeetRank
import Rule30.CompassQueueFlareDock

/-! A fixed incoming head occupies site 2 on a translated raw rail. Inverting precisely that physical cell switches the startup. No other bits carry it. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

variable (q : Key) (b : Bool) (e : Row)

theorem lower {d : Int} (j : Nat) (r : Same (start b q.polarity e) (2^j) d) :
    let x := start b q.polarity e
    frame x (2^j) (d-↑(Coda.find x d 0 q.reach j))≠x (d-↑(Coda.find x d 0 q.reach j)) := by
  intro x w
  obtain ⟨_,l,v⟩ := Odometer.first_spec (Coda.basis x d (2^j)) (Coda.rangeAt d 0 q.reach j)
  have a : Coda.basis x d (2^j) (Coda.find x d 0 q.reach j)=false := by
    rw [Coda.basis,w,Bool.xor_self]
  have z : Coda.find x d 0 q.reach j=Coda.rangeAt d 0 q.reach j := v a
  apply q.impossible b e j
  intro i u
  by_cases y : d≤i
  · exact r _ y
  let k := (d-i).toNat
  have m : k≤Coda.find x d 0 q.reach j := by rw [z,Coda.rangeAt];unfold k;omega
  have f : Coda.basis x d (2^j) k=false := by
    rcases Nat.eq_or_lt_of_le m with h|h
    · rw [h];exact a
    exact l _ h
  rw [Coda.basis,show d-↑k=i by unfold k;omega] at f
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ f

theorem right (i : Int) (h : 2<i) : start b q.polarity e i=e i := by
  rw [start,MovingReel.install,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem pin : start b q.polarity e 2=b := by
  have t := (Register.cells (install.station program (initial b q.polarity) e).2).2.2
  exact t.trans (Bool.not_not _)

theorem change : Carillon.flip (start b q.polarity e)=start (!b) q.polarity e := by
  funext i
  by_cases h : i=2
  · subst i;rw [Carillon.flip,if_pos rfl,pin,pin]
  simp [Carillon.flip,Chord.start,MovingReel.install,assign,h,initial]

structure Head where
  p : CTS.Program
  w : Word

namespace Head
variable (d : Head)

def base : Dial.Seal.Layout where
  p := d.p
  w := d.w
  d := 9
  n := 0
  mask i := Flare.bit (38+i)
  room := by decide
  low _ _ := rfl

def shift := (2:Int)-d.base.runner.tap 1
def refClock := Flare.Dock.translate d.shift d.base.runner
def east := d.refClock.x
def row := start b q.polarity d.east

theorem placed : d.refClock.tap 1=2 := by rw [refClock,Flare.Dock.tap,shift];omega

theorem upper : 2<d.refClock.d := by
  have t := d.refClock.decrease 0
  rw [d.placed,Clock.tap] at t
  omega

theorem stable : Same (d.row q b) d.refClock.P d.refClock.d := by
  intro i l
  have h : ∀j≥d.refClock.d,d.row q b j=d.refClock.x j :=
    fun j w => right q b d.east j (by have := d.upper;omega)
  rw [Ruler.same h _ _ l,d.refClock.H _ l,h _ l]

end Head

end Rule30.Copper.Chord
