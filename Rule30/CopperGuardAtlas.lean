import Rule30.CopperGuardTrackUnique
/-!
A fixed Track program with a self-returning high branch.
A lookup record has the same length and population under
both choices. Its first expanded cell is the stored bit.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

def P : Word := [true,false,true,true,false]
def image (w : Word) := w.flatMap (Track.emit P)
def zeros (n : Nat) := List.replicate n false
def tile (a : Bool) : Word := [a,!a,false,false]
def menu (f : Nat → Bool) : Nat → Word
  | 0 => tile (f 0)
  | n+1 => tile (f (n+1)) ++ menu f n

theorem fixed : TrackSignal.Anchor P 0 := ⟨rfl,rfl⟩

theorem append (x y : Word) : image (x++y)=image x++image y := List.flatMap_append

theorem scale (x : Word) : (image x).length=x.length+4*x.count true := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [image,List.flatMap_cons,List.length_append,←image,ih,List.count_cons]
    cases b <;> simp [Track.emit,P] <;> omega

theorem low (n : Nat) : (zeros n).length=n ∧ (zeros n).count true=0 := by
  simp [zeros,List.count_replicate]

theorem uniform (f : Nat → Bool) (n : Nat) :
    (menu f n).length=4*(n+1) ∧ (menu f n).count true=n+1 := by
  have q (a : Bool) : (tile a).length=4 ∧ (tile a).count true=1 := by
    cases a <;> exact ⟨rfl,rfl⟩
  induction n with
  | zero => exact q _
  | succ n ih =>
    rw [menu,List.length_append,List.count_append,(q _).1,(q _).2,ih.1,ih.2]
    omega

theorem record (a : Bool) :
    (image (tile a)).length=8 ∧ (image (tile a))[0]?=some a := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem skip (x y : Word) (i : Nat) :
    (x++y)[x.length+i]?=y[i]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem fetch (f : Nat → Bool) (n i : Nat) (l : i≤n) :
    (image (menu f n))[8*(n-i)]?=some (f i) := by
  induction n with
  | zero =>
    rw [show i=0 by omega,menu]
    exact (record _).2
  | succ n ih =>
    rw [menu,append]
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [Nat.sub_self,Nat.mul_zero,List.getElem?_append_left (by rw [(record _).1];decide)]
      exact (record _).2
    rw [show 8*(n+1-i)=(image (tile (f (n+1)))).length+8*(n-i)
      by rw [(record _).1];omega,skip]
    exact ih (by omega)

end Rule30.Copper.GuardAtlas
