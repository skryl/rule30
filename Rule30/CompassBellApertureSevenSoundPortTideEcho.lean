import Rule30.CompassBellApertureSevenSoundPortTidePatch

/-!
An authenticated flag gives a later full turn on the very cell
that broke. Delete eight trailing zeros and this extra turn fails,
even though the earlier receiver, guard and phase all match.
The delay is determined by two Queue taps.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base interior)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has)
open Rotor.Front.Pair.Compass.Pulse (Word)
open ForwardLoom.Glass (Covers above higher fixed moved)
open Ruler (frame)


def echoTap (c : Clock) (i : Nat) := c.tap (address i+155)
def lag (c : Clock) (i : Nat) := (pivot c i-13-echoTap c i).toNat
def tone (D k : Nat) := Canal.clock (12+D+k)
def Play (c : Clock) (i : Nat) := ∀k<14,
  frame c.x (c.P*stamp i true+(lag c i+k)) (echoTap c i-↑k)=tone (lag c i) k
def Both (c : Clock) (i : Nat) := Ready c i ∧ Play c i

theorem down (c : Clock) (i : Nat) : echoTap c i≤pivot c i-154 := level c (address i+1) 154

theorem gap (c : Clock) {i j : Nat} (h : i<j) : pivot c j≤echoTap c i-26 := by
  have a : address i+155+26≤address j+1 := by unfold address command;omega
  have b := level c (address i+155) 26
  rcases Nat.eq_or_lt_of_le a with l|l
  · rw [l] at b
    exact b
  have d := c.decreasing l
  unfold pivot echoTap
  omega

theorem sealPoint {a b : Clock} {p : Int} {i : Nat} (h : Covers a b p)
    (l : p≤echoTap b i) : echoTap a i=echoTap b i := h.tap l

theorem saveBoth {a b : Clock} {p : Int} {i : Nat} (h : Covers a b p)
    (l : p≤echoTap b i-13) (d : Both b i) : Both a i := by
  have r := down b i
  refine ⟨save h (by omega) d.1,?_⟩
  intro j f
  rw [lag,point (i:=i) h (by omega),sealPoint (i:=i) h (by omega),h.P,
    Ruler.same h.x _ _ (by omega)]
  exact d.2 j f

def printBand (x : Row) (q : Int) (t D : Nat) : Nat → Row
  | 0 => x
  | n+1 => ForwardLoom.Glass.set (printBand x q t D n) (q-↑n) (t+(D+n)) (tone D n)

theorem keepBand (x : Row) (q : Int) (t D n : Nat) (j : Int) (l : q+1≤j) :
    printBand x q t D n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [printBand,above _ _ _ _ _ (by omega),ih]

theorem readBand (x : Row) (q : Int) (t D n k : Nat) (h : k<n) :
    frame (printBand x q t D n) (t+(D+k)) (q-↑k)=tone D k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : k=n
    · rw [printBand,z,ForwardLoom.Glass.fixed]
    rw [printBand,higher _ _ _ _ _ _ (by omega),ih (by omega)]

def echoRow (c : Clock) (i : Nat) := printBand c.x (echoTap c i) (c.P*stamp i true) (lag c i) 14

theorem echoBase (c : Clock) (i : Nat) : Base (echoRow c i) (echoTap c i-13) 47 := by
  intro j h
  unfold echoRow
  rw [printBand,ForwardLoom.Glass.set,if_pos (show j<echoTap c i-↑(13:Nat) by omega)]
  rfl

theorem echoKeep (c : Clock) (i : Nat) (j : Int) (l : echoTap c i+1≤j) :
    echoRow c i j=c.x j := keepBand _ _ _ _ _ _ l

namespace Deck
variable {r : Nat} (a : Deck r) (i : Nat)

def addEcho : Deck r where
  c := {
    x := echoRow a.c i
    d := a.c.d
    P := a.c.P
    E := a.c.E
    H := by
      intro j l
      have := bound a.c i
      have := down a.c i
      rw [Ruler.same (echoKeep a.c i) _ _ (by omega),echoKeep a.c i _ (by omega)]
      exact a.c.H _ l
    B := fun k => (a.c.d-Queue.Flare.inspect (echoTap a.c i-13) (2^(r+k))).toNat
    L := by
      intro k
      have := bound a.c i
      have := down a.c i
      have := interior (echoTap a.c i-13) (2^(r+k))
      rw [a.power,←Nat.pow_add,
        show a.c.d-↑(a.c.d-Queue.Flare.inspect (echoTap a.c i-13) (2^(r+k))).toNat=
          Queue.Flare.inspect (echoTap a.c i-13) (2^(r+k)) by omega]
      exact (echoBase a.c i).changed _
  }
  power := a.power

theorem echoCovers : Covers (a.addEcho i).c a.c (echoTap a.c i+1) :=
  ⟨rfl,rfl,rfl,echoKeep a.c i⟩

theorem sealStays : echoTap (a.addEcho i).c i=echoTap a.c i := by
  apply Rightmost.unique ((a.addEcho i).c.change (address i+155))
  have d := a.c.change (address i+155)
  constructor
  · have z : frame a.c.x (a.c.P*2^(address i+155)) (echoTap a.c i)≠frame a.c.x 0 (echoTap a.c i) := by
      rw [Ruler.origin]
      exact d.1
    have g := moved (echoKeep a.c i) z
    rw [Ruler.origin] at g
    exact g
  intro j l
  rw [(a.echoCovers i).row _ _ (by omega),(a.echoCovers i).x _ (by omega)]
  exact d.2 j l

theorem pivotStays : pivot (a.addEcho i).c i=pivot a.c i :=
  point (a.echoCovers i) (by have := down a.c i;omega)

theorem playing : Play (a.addEcho i).c i := by
  intro j h
  rw [lag,a.pivotStays i,a.sealStays i]
  exact readBand a.c.x (echoTap a.c i) (a.c.P*stamp i true) (lag a.c i) 14 j h

def add := (a.push i).addEcho i

theorem covers : Covers (a.add i).c a.c (pivot a.c i+1) := by
  apply ((a.push i).echoCovers i).trans (a.cover i)
  have := down (a.push i).c i
  rw [a.stays] at this
  omega

theorem both : Both (a.add i).c i :=
  ⟨save ((a.push i).echoCovers i) (by have := down (a.push i).c i;omega)
    (a.ready i),(a.push i).playing i⟩

end Deck
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
