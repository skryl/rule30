import Rule30.ForwardLoomSpool

/-! The prehistory depends on raw length and the number of ones.
It replaces a nonempty final run by the blocks that really write it.
The installer never executes a tag step. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live plus)
open Spark.Source (group groupSize tape cfg program atStep)

def depth (n : Nat) (w : Word) := (27*n-weight w)/2
def steps (n : Nat) (w : Word) := 4*depth n w
def older (n : Nat) (w : Word) :=
  let z := depth n w
  pack (lead n z)++w.take (w.length-2*births n z)

variable {n b c z : Nat} {s w : Word}

theorem Valid.lengthIn (h : Valid n b z s) (l : c≤n) : (input n b c z s).length=size n := by
  have := h.low;have := h.high;have := h.le
  rw [input,List.length_append,remain,List.length_append,(packed s).1,h.length,
    Fold.tail,List.length_append,Fold.coreSize n l,Fold.endRun,groupSize,groupSize,size,births]
  omega

theorem Valid.measured (h : Valid n b z s) (l : c≤n) : weight (input n b c z s)=27*n-2*z := by
  have := h.low;have := h.high;have := h.le
  rw [input,count,remain,count,(packed s).2,h.ones,Fold.tail,count,
    Fold.core,tape,count,Fold.endRun,tokens,tokens,tokens,tokens,Fold.boundary,births]
  omega

theorem Valid.density (h : Valid n b z s) (l : c≤n) : depth n (input n b c z s)=z := by
  have := h.low
  rw [depth,h.measured l];omega

theorem Valid.expand (h : Valid n b z s) (l : c≤n) :
    older n (input n b c z s)=full n b c z s := by
  rw [older,h.density l]
  have e : (input n b c z s).length-2*births n z=(remain n b c s).length := by
    rw [input,List.length_append,groupSize];omega
  rw [e,input,List.take_left,full,Fold.input]
  change _=pack (lead n z++s)++_
  rw [combine,List.append_assoc];rfl

theorem Valid.reaches (h : Valid n b z s) (c : Nat) :
    state program (full n b c z s) (4*z)=CTS.initial program (input n b c z s) := by
  have e : full n b c z s=pack (lead n z)++remain n b c s := by
    change pack (lead n z++s)++_=_
    rw [combine,List.append_assoc];rfl
  have d : (flags (lead n z)).length=z := by rw [flags,List.length_map,h.width]
  rw [e]
  change atStep (cfg 0 (Cadence.pad (flags (lead n z))++remain n b c s)) (4*z)=_
  conv => lhs;arg 2;rw [←d]
  rw [Cadence.pass,active,lead,homogeneous];rfl

structure Past (n : Nat) (w : Word) : Prop where
  positive : 0<n
  current : w.length=size n
  former : (older n w).length=Fold.size n
  low : 0<steps n w
  high : steps n w≤4*n
  link : state program (older n w) (steps n w)=CTS.initial program w

theorem Valid.past (h : Valid n b z s) (l : c≤n) : Past n (input n b c z s) := by
  have := h.high;have := h.low
  refine ⟨h.positive,h.lengthIn l,?_,?_,?_,?_⟩
  · rw [h.expand l];exact Fold.lengthIn n h.previous l
  · rw [steps,h.density l];omega
  · rw [steps,h.density l];omega
  rw [h.expand l,steps,h.density l]
  exact h.reaches c

namespace Past

theorem prior (p : Past n w) : live program (older n w) (steps n w) := by
  intro i l
  apply Spark.Source.before
  change i<(older n w).length
  rw [p.former]
  have := p.high;unfold Fold.size;omega

theorem later (p : Past n w) (k : Nat) :
    state program (older n w) (steps n w+k)=state program w k := by
  rw [state,plus]
  exact congrArg (fun x => iterateSource CTS.next x k) p.link

theorem continueTo (p : Past n w) {k : Nat} (a : live program w k) :
    live program (older n w) (steps n w+k) := by
  intro d h
  by_cases l : d<steps n w
  · exact p.prior d l
  rw [show d=steps n w+(d-steps n w) by omega,p.later]
  exact a _ (by omega)

theorem margin (p : Past n w) : steps n w+size n+8≤Fold.index n := by
  have := Spark.Source.popSmall n;have := p.positive;have := p.high
  unfold Fold.index size;omega

end Past
end Rule30.ForwardLoom.Spool
