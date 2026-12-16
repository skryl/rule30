import Rule30.CopperGuardAtlas

/-!
Each vote contributes two copies and hence eight extra output
positions if high. The complemented copies are placed after
the menu. They keep the total expanded length and the raw
command count independent of the chosen entry.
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

def double (z : Word) : Word := z.flatMap fun a => [a,a]
def room (h n : Nat) := 10*n+8≤2*2^h
def left (h : Nat) (z : Word) := zeros (2*2^h-10*z.length) ++ double z
def right (h : Nat) (z : Word) :=
  double (z.map Bool.not) ++ zeros (3*2^h-10*z.length-8)
def sheet (h : Nat) (f : Nat → Bool) (z : Word) := left h z ++ menu f z.length ++ right h z
def samples (h n : Nat) := 5*2^h-12*n-4

theorem two (z : Word) :
    (double z).length=2*z.length ∧ (double z).count true=2*z.count true := by
  induction z with
  | nil => exact ⟨rfl,rfl⟩
  | cons a z ih =>
    rw [double,List.flatMap_cons,←double,List.length_append,List.count_append,ih.1,ih.2]
    cases a <;> simp [List.count_cons] <;> omega

theorem counts (z : Word) :
    z.count true+(z.map Bool.not).count true=z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,List.length_cons]
    cases a <;> simp <;> omega

variable (h : Nat) (f : Nat → Bool) (z : Word)

theorem balanced (r : room h z.length) :
    (sheet h f z).length=samples h z.length ∧ (sheet h f z).count true=3*z.length+1 := by
  simp only [sheet,left,right,List.length_append,List.count_append,(two _).1,(two _).2,
    List.length_map,(uniform _ _).1,(uniform _ _).2,(low _).1,(low _).2]
  have a := counts z
  unfold room at r
  unfold samples
  omega

theorem sized (r : room h z.length) :
    (image (sheet h f z)).length=size h := by
  rw [scale,(balanced h f z r).1,(balanced h f z r).2]
  unfold room at r
  unfold size samples
  omega

theorem position (r : room h z.length) :
    (image (left h z)).length+8*(z.length-z.count true)=2^h*2 := by
  rw [scale,left,List.length_append,List.count_append,(two _).1,(two _).2,
    (low _).1,(low _).2]
  have := List.count_le_length (l:=z) (a:=true)
  unfold room at r
  omega

theorem lookup (r : room h z.length) :
    chosen (image (sheet h f z)) h=f (z.count true) := by
  have p := GuardTrack.get _ (sized h f z r)
  rw [sheet,List.append_assoc,append,append,←position h z r,skip,
    List.getElem?_append_left (by rw [scale,(uniform _ _).1,(uniform _ _).2];omega),
    fetch _ _ _ List.count_le_length] at p
  rw [sheet,List.append_assoc,append,append]
  exact (Option.some.inj p).symm

end Rule30.Copper.GuardAtlas
