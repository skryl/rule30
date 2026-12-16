import Rule30.CopperForteGeneration

/-! In the reduced first generation, consecutive pairs come from the odd and even controller lanes. Both selectors carry one high in each translated short shadow frame. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

theorem add (u v : Word) : population (u++v)=population u+population v := by
  rw [population,List.filter_append,List.length_append];rfl

theorem paired (w e o : Word)
    (h : ∀i,w[2*i]?=o[i]?) (g : ∀i,w[2*i+1]?=e[i]?) (n : Nat) :
    population (w.take (2*n))=population (o.take n)+population (e.take n) := by
  induction n with
  | zero => simp [population]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.take_succ,List.take_succ,List.take_succ,
      List.take_succ,add,add,add,add,h n,g n,ih]
    omega

theorem zero (n : Nat) : population (Track.Z n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Track.Z,List.replicate_succ];exact ih

theorem zeros (a b : Nat) : population ((Track.Z a).take b)=0 := by
  rw [Track.Z,List.take_replicate]
  exact zero _

theorem window (r t : Word) (n j i : Nat) (a : j<i) (b : i≤n) :
    let z := r++(Track.frame [true] j n++t)
    z[r.length+i]?=some false ∧ population (z.take (r.length+i))=population r+1 := by
  have d := Verse.bit i j n b
  rw [decide_eq_false (by omega)] at d
  have g := (List.getElem?_eq_some_iff.mp d).choose
  dsimp only
  refine ⟨?_,?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_append_left g,d]
  rw [List.take_append,add,List.take_append_of_le_length (Nat.le_of_lt g),Track.frame,
      List.take_append_eq_append_take,List.take_of_length_le
        (by rw [List.length_append,Track.Z_length,List.length_singleton];omega),
      add,add,zero,zeros,show population [true]=1 from rfl]

def view (l : Lane) := Track.Latch.view alphabet l
def half (s : Word) := Verse.reduced s Verse.depth

theorem lower (s : Word) (i : Nat) : (half s)[2*i]?=(view .odd s)[i]? := by
  have st : Lane.odd.stride (Track.Latch.enlarge alphabet).B=2^(Verse.depth+2) := Verse.stride
  rw [half,Verse.reduced,Track.thin_at,Track.pick_at_of_pos (Nat.two_pow_pos _),
    view,Track.Latch.view,st,Track.pick_at_of_pos (Nat.two_pow_pos _),
    show Lane.odd.offset _=0 from rfl,Nat.pow_add,Nat.mul_assoc]
  rw [←Nat.mul_assoc 2 2]

theorem upper (s : Word) (i : Nat) : (half s)[2*i+1]?=(view .even s)[i]? := by
  have st : Lane.even.stride (Track.Latch.enlarge alphabet).B=2^(Verse.depth+2) := Verse.stride
  have os : Lane.even.offset (Track.Latch.enlarge alphabet).B=2^(Verse.depth+1) := Verse.offset
  rw [half,Verse.reduced,Track.thin_at,Track.pick_at_of_pos (Nat.two_pow_pos _),
    view,Track.Latch.view,st,os,Track.pick_at_of_pos (Nat.two_pow_pos _)]
  rw [show 2^Verse.depth*(2*(2*i+1))+0=2^(Verse.depth+2)*i+2^(Verse.depth+1) by
      rw [Nat.mul_add 2,Nat.mul_add (2^Verse.depth),Nat.mul_one,←Nat.mul_assoc,Nat.pow_succ,
        Nat.pow_add,Nat.pow_one,Nat.add_zero,←Nat.mul_assoc _ 2 i]]

end Rule30.Copper.Forte
