import Rule30.TrackChimeTable
import Rule30.TrackChimePeak

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

namespace Order

theorem actual (a : High (boundary P w) i) : samples P w i=true := by
  have h := (ForwardLoom.Trio.high P w i).mpr a
  exact (Walker.true_bit _ _ _ (ForwardLoom.Trio.alive h)).trans h

theorem pair (hP : 0<P.length) (a : High (boundary P w) i)
    (b : High (boundary P w) j) (r : i<j) (s : j≤i+13) :
    next (samples P w) i j := by
  refine ⟨actual a,r,actual b,?_⟩
  have a' := (ForwardLoom.Trio.high P w i).mpr a
  have b' := (ForwardLoom.Trio.high P w j).mpr b
  intro m l t
  rw [samples,Walker.true_bit _ _ _ (ForwardLoom.Trio.previous (ForwardLoom.Trio.alive b') (Nat.le_of_lt t))]
  change raw P w m=false
  cases u : raw P w m with
  | false => rfl
  | true =>
    have y := ForwardLoom.Trio.spaced hP w
    have := ForwardLoom.Trio.separated y l a' u
    have := ForwardLoom.Trio.separated y t u b'
    omega

theorem spaced (hP : 0<P.length) (a : next (raw P w) i j) : 7≤j-i ∧ j-i≤13 := by
  obtain ⟨l,m⟩ := (ForwardLoom.Trio.spaced hP w).2 _ a.2.2.1
  have f : ForwardLoom.Trio.Recent (raw P w) j i := ⟨a.1,a.2.1,a.2.2.2⟩
  rcases ForwardLoom.Trio.history (raw P w) j with ⟨b,_⟩|⟨u,t,r⟩
  · have := b i a.2.1
    simp_all only [a.1,Bool.true_eq_false]
  have := f.latest t.2.1 t.1
  have := t.latest f.2.1 f.1
  omega

def series (P w : Word) (i j k l : Nat) :=
  next (samples P w) i j ∧ next (samples P w) j k ∧ next (samples P w) k l

def pattern (a b c d : Nat) :=
  startGap ((b-a)%35) ∧ (c-b)%35=13 ∧ (d-c)%35=22

def tune (a b c d : Nat) := (a=31 ∨ a=26) ∧ b=18 ∧ c=31 ∧ d=18

theorem sound (hP : 0<P.length) (a : series P w i j k l)
    (b : pattern (moment P w i) (moment P w j) (moment P w k) (moment P w l)) :
    Weave.Stops (machine P).compile (false,w) := by
  apply Classical.byContradiction
  intro f
  have eq : samples P w=raw P w := by
    funext n
    exact Walker.true_bit _ _ _ (fun e => f ⟨n,e⟩)
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨r,s,t⟩
  rw [gapValue x] at r
  rw [gapValue y] at s
  rw [gapValue z] at t
  rw [eq] at x y z
  obtain ⟨rfl,rfl⟩ := decode (show extra P<35 from Nat.mod_lt _ (by decide))
    (spaced hP x) (spaced hP y) (spaced hP z) r s t
  exact f (Triple.sound hP j ((ForwardLoom.Trio.three P w j).mp ⟨y.1,z.1,z.2.2.1⟩))

theorem patternOf (a : series P w i j k l) (b : tune
    (tone P w i) (tone P w j) (tone P w k) (tone P w l)) :
    pattern (moment P w i) (moment P w j) (moment P w k) (moment P w l) := by
  have := increasing P w a.1.2.1
  have := increasing P w a.2.1.2.1
  have := increasing P w a.2.2.2.1
  unfold tune tone at b
  unfold pattern startGap
  omega

end Order

end Rule30.TrackChime
