import Rule30.TrackChimeFuseCells

namespace Rule30.TrackChime.Fuse
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! The suffix depends on the input length alone. A linear
bound suffices, including the final marker and alignment zeroes. -/

def R (r : Nat) := 2^r
def fits (n r : Nat) := 33*n<R r
def before (n r : Nat) := 672*R r-352-2480*n
def after (r : Nat) := 48*R r-3
def ender (n r : Nat) := Z (before n r) ++ [true] ++ Z (after r)
def input (v : Word) (r : Nat) := blocks v ++ spread (ender v.length r)
def stem (v : Word) (r : Nat) := false :: (plates v ++ Z (before v.length r))
def tape (v : Word) (r : Nat) := stem v r ++ bank ++ Z (after r)
def target (v : Word) (r : Nat) := 42*R r-33*pop v
def amount (v : Word) (r : Nat) := 45*R r-33*pop v

theorem choose (n : Nat) :
    ∃r,fits n r ∧ R r≤66*n+2 := by
  suffices ∀M : Nat,33*n<2^M → ∃r,fits n r ∧ R r≤66*n+2 from
    this (33*n) Nat.lt_two_pow_self
  intro M
  induction M with
  | zero => exact fun h => ⟨0,h,by unfold R;omega⟩
  | succ M ih =>
    intro h
    by_cases t : 33*n<2^M
    · exact ih t
    exact ⟨M+1,h,by rw [R,Nat.pow_succ];omega⟩

variable (v : Word) (r : Nat)

theorem bound (h : fits v.length r) : 33*pop v<R r := by
  have := FanIn.population v
  unfold fits at h
  omega

theorem width (h : fits v.length r) :
    (input v r).length+1323+9372*v.length=2880*R r := by
  rw [input,List.length_append,block_size,Rally.spread_size,ender,List.length_append,
    List.length_append,Z_length,Z_length,show [true].length=1 by rfl]
  unfold fits at h
  unfold before after
  omega

theorem linear (n : Nat) :
    ∃r,fits n r ∧ ∀w : Word,w.length=n → (input w r).length≤180708*n+4437 := by
  obtain ⟨s,g,l⟩ := choose n
  refine ⟨s,g,?_⟩
  intro w e
  have := width w s (by rw [e];exact g)
  omega

theorem pad (h : fits v.length r) : TrackUniform.pad (input v r)=1 := by
  rw [TrackUniform.pad]
  have := width v r h
  omega

theorem first :
    (Latch.machine P).state (false,input v r) 2=(false,tape v r) := by
  have l : (input v r).length%4=1 := by
    rw [input,List.length_append,block_size,Rally.spread_size];omega
  have q : sel (input v r)=sel (blocks v) ++ ender v.length r := by
    rw [input,Rally.sel_append _ _ (by rw [block_size];omega),Rally.spread_sel]
  rw [Latch.selected P _ 0 l]
  change (false,[false] ++ write (sel (input v r)))=_
  rw [q,ender,split,split,split,zeros,zeros,show write [true]=bank from rfl,
    tape,stem,plates]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem stem_size (h : fits v.length r) :
    (stem v r).length+31=16*target v r := by
  rw [stem,List.length_cons,List.length_append,Z_length,before,target]
  have := output_size v
  have := bound v r h
  unfold fits at h;omega

theorem tape_size (h : fits v.length r) :
    (tape v r).length=16*amount v r := by
  rw [tape,List.length_append,List.length_append,size,Z_length,after]
  have q := stem_size v r h
  have := bound v r h
  unfold target at q
  unfold amount
  omega

theorem hidden (i : Nat) (l : 16*i<(stem v r).length) :
    (stem v r)[16*i]?=some false := by
  cases i with
  | zero => rfl
  | succ i =>
    have u : Clear 0 (plates v ++ Z (before v.length r)) :=
      clear_append (output_clear v) (clear_zero _ _)
    rw [stem,List.length_cons,Nat.mul_succ] at l
    rw [stem,Nat.mul_succ,show 16*i+16=16*i+15+1 by omega,List.getElem?_cons_succ]
    exact u _ (by omega) (by omega)

end Rule30.TrackChime.Fuse
