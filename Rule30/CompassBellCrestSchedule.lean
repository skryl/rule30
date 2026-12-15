import Rule30.CompassBellCrestRoof
import Rule30.CompassBellCrestSite

/-!
Put the installation at half the first deadline. Every nonempty
opening falls in the last half before its own deadline, so that
the preceding record was at exactly one level less.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def launch (B : Nat) (p : Target) (w : Word) (j : Nat) :=
  date B p j (steps p w j)

def top (B : Nat) (p : Target) (w : Word) (j : Nat) :=
  6*rank B j (steps p w j)

def base (B : Nat) (w : Word) := 6*rank B 0 w-1

def tick (B : Nat) (p : Target) (w : Word) (j : Nat) :=
  launch B p w j-cycle (base B w)

def last (p : Target) (w : Word) (j : Nat) :=
  terminal p j (steps p w j)

def delay (d : Word) := 11+Port.margin d

structure Ready (B : Nat) (d w : Word) : Prop where
  positive : 0<B
  enough : Port.margin d≤6*B+11
  input : w≠[]

theorem increasing {i j : Nat} (h : i<j) : cycle i<cycle j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := twice j
    have b := nonzero j
    by_cases e : i=j
    · subst j;omega
    have m := ih (by omega)
    omega

theorem sizeBound (j : Nat) : 12*j+24≤size j := by
  induction j with
  | zero => decide
  | succ j ih => rw [grow];omega

variable (B : Nat) (p : Target) (w : Word) (j : Nat)

theorem major (ne : steps p w j≠[]) :
    cycle (top B p w j)<2*launch B p w j ∧
    launch B p w j≤cycle (top B p w j) ∧
    (launch B p w j=cycle (top B p w j) ↔ last p w j) := by
  unfold top cycle
  rw [Port.Signal.period]
  exact ceiling B p j _ ne

theorem distanceNext :
    launch B p w j+size (B+j) ≤ launch B p w (j+1) := by
  rw [launch,launch,steps]
  generalize steps p w j=u
  cases u with
  | nil =>
    have a := Port.Signal.positive (B+j)
    rw [date,body,nextWord,date,body,←Nat.add_assoc B,grow]
    omega
  | cons a u =>
    have f := advance B p j a u
    have g := (span B p j a u).1
    rw [nextWord]
    by_cases e : emit p j a=[]
    · rw [e,List.append_nil];omega
    have q := later B p (j+1) u _ e
    omega

theorem spare (ne : steps p w j≠[]) (ordinary : ¬last p w j) :
    launch B p w j+size (B+j)≤cycle (top B p w j) := by
  have a := major B p w j ne
  have u := a.2.1
  have v := mt a.2.2.mp ordinary
  unfold launch top cycle at *
  rw [Port.Signal.period] at u v ⊢
  cases e : steps p w j with
  | nil => contradiction
  | cons b r =>
    rw [e] at u v
    rw [rank,List.length_cons,show B+j+(r.length+1)-1=B+j+r.length by omega] at u v ⊢
    cases r with
    | nil =>
      rw [List.length_nil,Nat.add_zero,date,Nat.mul_comm 13] at u v ⊢
      have f := Nat.lt_of_le_of_ne u v
      rw [Nat.mul_lt_mul_left (Port.Signal.positive _)] at f
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ f
    | cons b' u' =>
      have f := advance B p j b (b'::u')
      have k := (upper B p (j+1) b' u').1
      have g := (span B p j b (b'::u')).1
      rw [List.length_cons,show B+j+(u'.length+1)=B+(j+1)+u'.length by omega]
      unfold due at k
      omega

variable {B : Nat} {d w : Word} (s : Ready B d w)
include s

theorem Ready.fits : Port.margin d≤base B w+12 := by
  have q := List.length_pos_iff.mpr s.input
  have e := s.enough
  unfold base rank
  omega

theorem Ready.first : base B w+1=top B p w 0 := by
  have q := List.length_pos_iff.mpr s.input
  have e := s.positive
  rw [top,steps,base,rank]
  omega

theorem Ready.small : delay d<size (B+j) := by
  have a := sizeBound (B+j)
  have b := s.enough
  unfold delay
  omega

theorem Ready.ages : cycle (base B w)+tick B p w j=launch B p w j := by
  have h : cycle (base B w)<launch B p w j := by
    induction j with
    | zero =>
      have a := (major B p w 0 s.input).1
      rw [←s.first p,twice] at a
      omega
    | succ j ih =>
      have := distanceNext B p w j
      omega
  unfold tick
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
