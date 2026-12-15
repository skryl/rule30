import Rule30.CompassCaliperCommand

/-!
Initialization needs a lower head at or below the left
boundary of the installed patch. First walk it to the first one.
Any additional blank padding on the left is harmless. The
header is loaded before the first strobe.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open ForwardTandem (opening load)
open ForwardSlice (Device device)
open CTS (initial next)
open Plan (Target)
open Pulse (Word)
open Siren (target input after)

def Start (d : Nat) (x : Row) (l : Int) (z : State) :=
  z.slot=0 ∧ ∃ e, Reset x l e ∧ Check (follow d ⟨x,e⟩) true z.view

inductive Prefix (size d : Nat) (x : Row) (l : Int) : Nat → State → Prop
  | begin {z} : Start d x l z → Prefix size d x l 0 z
  | more {s t m b} : Prefix size d x l m s → Step d (load size d x) s b t →
      Prefix size d x l (m+1) t

def Before (p : Target) (w : Word) (l : Int) := l≤(Siren.install p).start w
def Visit (p : Target) (w : Word) (l : Int) :=
  Prefix (target p).prog.size (dim p) (input p w) l

variable {p : Target} {w : Word} {l : Int} {m n size d : Nat} {x y z : State} {u : Row}

theorem Start.unique (a : Start d u l x) (h : Start d u l y) : x=y := by
  obtain ⟨i,_,r,f⟩ := a
  obtain ⟨j,_,s,g⟩ := h
  obtain rfl := r.unique s
  cases x;cases y
  exact (State.mk.injEq ..).mpr ⟨(f.unique g).2,i.trans j.symm⟩

theorem Prefix.unique (a : Prefix size d u l m x) (h : Prefix size d u l m y) : x=y := by
  induction a generalizing y with
  | begin f =>
    cases h with
    | begin g => exact f.unique g
  | more _ f ih =>
    cases h with
    | more h g =>
      obtain rfl := ih h
      exact (f.unique g).2

theorem loaded (p : Target) (w : Word) :
    load (target p).prog.size (dim p) (input p w)=device (target p).prog :=
  ForwardTandem.loaded (target p).prog (Siren.encode w)

theorem edgeInput (p : Target) (w : Word) :
    (Siren.install p).start w=edge (target p).prog (Queue.launch 0 (Siren.encode w)) := by
  let q := (target p).prog
  change -2*↑((Queue.panel q).P*Queue.launch 0 (Siren.encode w)+1:Nat)=
    edge q (Queue.launch 0 (Siren.encode w))
  unfold edge width
  omega

theorem entry (h : Before p w l) :
    ∃ z, Start (dim p) (input p w) l z ∧ Tracks p z (Siren.start p w) := by
  let q := (target p).prog
  let s := Queue.launch 0 (Siren.encode w)
  have u : input p w=(Queue.panel q).stream s := Queue.encoded q (Siren.encode w)
  have a : l≤edge q s := (edgeInput p w) ▸ h
  refine ⟨⟨deck q (s+1),0⟩,⟨rfl,edge q s,?_,?_⟩,rfl,Swing.blockEnd w,0,?_,rfl⟩
  · rw [u]
    exact reset (leftmost q s) a
  · rw [u]
    have f : follow (dim p) ⟨(Queue.panel q).stream s,edge q s⟩=edgeView q (s+1) := by
      rw [edgeView,stride]
      exact (View.mk.injEq ..).mpr ⟨(Queue.panel q).clock s 1,rfl⟩
    rw [f]
    exact Caliper.launch q (by omega)
  apply Fin.ext
  simp [Siren.start,initial,Queue.phase]

theorem sound (h : Before p w l) (a : Visit p w l m x) :
    Tracks p x (after (Siren.start p w) m) := by
  induction a with
  | begin f =>
    obtain ⟨z,g,q⟩ := entry h
    rwa [f.unique g]
  | more _ g ih =>
    rw [loaded] at g
    rw [Siren.add]
    exact (ih.advance g).1

theorem complete (h : Before p w l) (a : (after (Siren.start p w) m).tape≠[]) :
    ∃ x, Visit p w l m x := by
  induction m with
  | zero =>
    obtain ⟨z,g,_⟩ := entry h
    exact ⟨z,.begin g⟩
  | succ n ih =>
    have z : (after (Siren.start p w) n).tape≠[] := by
      intro e
      rw [Siren.add,Siren.freeze e] at a
      contradiction
    obtain ⟨x,f⟩ := ih z
    obtain ⟨b,bh⟩ : ∃ b, (after (Siren.start p w) n).tape.head?=some b := by
      cases e : (after (Siren.start p w) n).tape with
      | nil => contradiction
      | cons b u => exact ⟨b,rfl⟩
    obtain ⟨y,g,_⟩ := (sound h f).command bh
    exact ⟨y,.more f (by rw [loaded];exact g)⟩

end Rule30.Rotor.Front.Pair.Compass.Caliper
