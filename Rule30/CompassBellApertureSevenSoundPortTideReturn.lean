import Rule30.CompassBellApertureSevenSoundPortTideCode

/-!
A late reference is read on the same stationary cell as the
broken return. Every genuine flag, including one with arbitrary
following packets, supplies all fourteen samples in phase.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare.Focus (age aged location)
open Pulse (Word)
open ForwardLoom.Glass (Covers)
open Ruler (frame)

def Rejoin (x : Row) (q : Int) (D : Nat) :=
  ∀k<14,run x (D+k) (q-13)=tone D k

def Returns (c : Clock) (i : Nat) :=
  ∀(n : Nat) (v : Word), c.E+n=Queue.launch (address i) (crest++v) →
    Rejoin (run c.x (c.P*n)) (spot c i n) (lag c i)

variable {c d : Clock} {i n : Nat} {p : Int}

theorem spacing (c : Clock) (i : Nat) :
    141≤lag c i ∧ echoTap c i+↑(lag c i)=pivot c i-13 := by
  have := down c i
  unfold lag
  omega

theorem Play.returns {e : Nat} (h : Play c i) (g : Covers d (age c e) p)
    (l : p≤echoTap c i-13) : Returns d i := by
  intro n v z k a
  have b := down c i
  have f : pivot d i=pivot c i := by
    have r : pivot (age c e) i=pivot c i := location ..
    exact (point (i:=i) g (by rw [r];omega)).trans r
  have y : echoTap d i=echoTap c i := by
    have r : echoTap (age c e) i=echoTap c i := location ..
    exact (sealPoint (i:=i) g (by rw [r];omega)).trans r
  have u : c.tap (Queue.limit (address i) crest)<echoTap c i-13 := by
    have t : c.tap (address i+177)≤echoTap c i-↑(22:Nat) := level c (address i+155) 22
    rw [Queue.limit,show crest.length=59 from rfl]
    change c.tap (address i+177)<_
    omega
  have r : ∀j≥echoTap c i-13,d.row n j=c.row (stamp i true) j := by
    intro j m
    rw [g.row _ _ (by omega),aged,←show d.E=e from g.E,z,Queue.added,
      Nat.add_comm,c.periodic _ _ _ _ (by omega)]
    rfl
  have t := Ruler.same r (lag c i+k) (echoTap c i-↑k) (by omega)
  rw [Clock.row,Clock.row,←Ruler.add,←Ruler.add] at t
  have le : lag d i=lag c i := by rw [lag,lag,f,y]
  rw [←run_add,spot,le,f,
    show pivot c i+↑(d.P*n:Nat)-13=echoTap c i-↑k+↑(d.P*n+(lag c i+k):Nat) by
      have := (spacing c i).2;omega]
  exact t.trans (h k a)

variable (a : CTS.Program) (w : Word)

theorem stable (i : Nat) : Returns (infinite a w) i :=
  ((root a).every i).2.returns (e:=Queue.launch 0 w)
    (p:=echoTap (root a).full.c i-13) ⟨rfl,rfl,rfl,by intros;rfl⟩ (Int.le_refl _)

theorem fixedReturns (l : i≤n) : Returns (clock a n w) i := by
  let q := prefixDeck a n
  have z := q.room n (Queue.launch 0 w) l
  rw [show echoTap (age q.c (Queue.launch 0 w)) i=echoTap q.c i from location ..] at z
  have g : Both q.c i := (root a).all _ _ (by omega)
  exact g.2.returns (q.lower n (Queue.launch 0 w)) z

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
