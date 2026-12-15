import Rule30.ForwardBounceState

/-!
Synchronous Queue observation. The front pair, rear pair and a
single origin walker advance on one elapsed time coordinate.
A report uses only the front read at an actual command. There is
no comparison of different times or bound on the number of steps.

The two moving pairs each use a regular test on their current
right suffix. The extra walker tests its origin. These are
external resources, so this gives no fixed local halt pattern.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (data code launch)
open Queue.Echo (Test verdict atEnd atMark)
open Pulse (Word)
open CTS (Program Config next initial halted)
open ForwardSlice (Device device)
open ForwardTandem (load loaded)

inductive Reports (H : Search) (d : Nat) (B : Bells) (table : Device) (test : Test) :
    State → Prop
  | read {x} : Seen H test x → Reports H d B table test x
  | follow {x y} : Command H d B table x y →
      Reports H d B table test y → Reports H d B table test x

def detect (H : Search) (d : Nat) (a : Desk) (table : Device) (test : Test) :=
  let B := ring H a
  ∃ t, Align B a.time t ∧ Reports H d B table test ⟨coast d a t,0⟩

def alarm (size d : Nat) (x : Row) (test : Test) :=
  detect (chase d) d (start d x) (load size d x) test

variable {O i d : Nat} {H : Search} {B : Bells} {Ready : Desk → Prop}
  {p : Program} {x : State} {c : Config p} {test : Test} {w : Word} {a : Desk}

theorem sound (f : Follows O d H Ready) (s : Schedule B O (2^i))
    (h : Tracks O i Ready x c) (g : Reports H d B (device p) test x) :
    Halts next (verdict test) c := by
  induction g generalizing c with
  | read a => exact ⟨0,(h.seen f).mp a⟩
  | follow a _ ih =>
    obtain ⟨n,v⟩ := ih (h.advance f s a)
    exact ⟨n+1,v⟩

theorem complete (f : Follows O d H Ready) (s : Schedule B O (2^i))
    (h : Tracks O i Ready x c) (g : Halts next (verdict test) c) :
    Reports H d B (device p) test x := by
  obtain ⟨n,u⟩ := g
  induction n generalizing x c with
  | zero => exact .read ((h.seen f).mpr u)
  | succ n ih =>
    rw [iterateSource] at u
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at u
      exact ih h u
    obtain ⟨y,m,k⟩ := h.next f s e
    exact .follow m (ih k u)

theorem generic (f : Follows (launch 0 w) d H Ready) (g : Ready a) (e : a.time=1)
    (p : Program) (test : Test) :
    Halts next (verdict test) (initial p w) ↔ detect H d a (device p) test := by
  have s := f.schedule g e
  obtain ⟨t,m,z⟩ := align s
  have v := point_depth false 0 w
  have k := point_depth true 0 w
  have y : launch 0 w+a.time=point false 0 w := by rw [e];rfl
  change launch 0 w+t=point true 0 w at z
  rw [←y] at v
  rw [←z] at k
  have l := f.move g v (u:=t) (by have := m.forward;omega) k (Nat.le_refl _)
  have h : Tracks (launch 0 w) (level 0 w) Ready ⟨coast d a t,0⟩ (initial p w) :=
    ⟨rfl,l,0,Fin.ext (by simp [initial,Queue.phase]),Nat.le_refl _,z⟩
  simp only [detect,e]
  constructor
  · exact fun u => ⟨t,m,complete f s h u⟩
  rintro ⟨r,q,u⟩
  obtain rfl := m.unique q
  exact sound f s h u

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  obtain ⟨f,g⟩ := installed p w
  rw [alarm,loaded]
  exact generic f g rfl p test

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) atEnd := by
  rw [←correct]
  simp [Halts,verdict,atEnd,halted]

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (atMark p.mark.val) := by
  rw [←correct]
  simp [Halts,verdict,atMark,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardBounce
