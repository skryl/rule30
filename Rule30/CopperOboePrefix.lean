import Rule30.CopperOboeTape

/-! Select the phase-five bit generated from the first differing register letter. This rank is strictly beyond every original input bit. -/
namespace Rule30.Copper.Oboe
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
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Verse (picked trail stem packet index A atY inspect align alignStem stride offset depth rank source fifth)

namespace Job
variable (z : Job) (v : Bool)

theorem position : ∃t,z.cells v=X::(trail z.r++picked v::t) := by
  have l := Verse.bigger z.order
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt l)
  have f : List.replicate (extra z.big) X=
      List.replicate (extra z.r) X++X::List.replicate k X := by
    have e (i j : Nat) : List.replicate (i+j) X=List.replicate i X++List.replicate j X := by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ (n:=i),ih,List.cons_append]
    rw [show extra z.big=extra z.r+(k+1) by omega,e,List.replicate_succ]
  rw [z.form,variableBank,Track.Mirror.variablePart]
  cases v
  · simp only [Verse.left,Verse.right,picked,Bool.false_eq_true,if_false]
    rw [f]
    simp only [trail,List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩
  simp only [Verse.left,Verse.right,picked,if_true]
  have e : List.replicate (extra z.big) Y=Y::List.replicate (extra z.big-1) Y := by
    rw [←List.replicate_succ,Nat.sub_add_cancel (by omega)]
  rw [e]
  simp only [trail,List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

theorem decomposition : ∃t,z.word v=stem z.r++(packet (picked v)++t) := by
  obtain ⟨t,w⟩ := z.position v
  change ∃t,Track.Latch.input alphabet controller (z.cells v)=_
  rw [w,Verse.form,List.flatMap_append,List.flatMap_cons,stem]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem projected : (Track.Latch.view alphabet .even (z.word v))[index z.r]?=some v := by
  obtain ⟨t,w⟩ := z.decomposition v
  have d := inspect v
  rw [w,Track.Latch.view_append alphabet _ _ (alignStem _),
    Track.Latch.view_append alphabet (packet (picked v)) t (align v false),index,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp d).choose,d]

theorem modulus : (z.word v).length%2^(Verse.depth+2)=2^Verse.depth := by
  have active : z.cells v≠[] := by rw [z.form];simp
  have first : Track.entry controller (z.cells v)=.even := by rw [z.form];rfl
  have hw : Track.Ready controller (z.cells v) :=
    (Script.Deck.correct Script.program (Script.initial z.built.code (z.start v))).1 0 active
  obtain ⟨t,r,_⟩ := Track.trace controller ((Track.Latch.enlarge alphabet).extra controller)
    (Script.Deck.nonempty Script.program) hw (Track.initial active)
  rw [first] at r
  have d := Track.Latch.end_offset alphabet controller [] r
  have st : Lane.even.stride (Track.Latch.enlarge alphabet).B=2^(Verse.depth+2) := Verse.stride
  have os : Lane.even.offset (Track.Latch.enlarge alphabet).B=2^(Verse.depth+1) := Verse.offset
  rw [st,os] at d
  exact Track.finish_mod d

def count := 4*((z.word true).length/2^(Verse.depth+2))+1
def chosen := Verse.rank Verse.depth z.count (index z.r)

theorem size : (z.word v).length=2^Verse.depth*z.count := by
  rw [z.uniform v,count,Nat.mul_succ,←Nat.mul_assoc,
    show 2^Verse.depth*4=2^(Verse.depth+2) by rw [Nat.pow_add],←z.modulus true]
  exact (Nat.div_add_mod _ _).symm

theorem past : (z.tape v).length+3≤z.chosen := by
  rw [tape,Weave.length,z.size v,chosen,Verse.rank,Verse.sweep]
  have t : 1≤z.count := Nat.succ_pos _
  have d : 2^Verse.depth*z.count=(2^Verse.depth-1)*z.count+z.count := by
    have e : 2^Verse.depth-1+1=2^Verse.depth := Nat.sub_add_cancel (Nat.two_pow_pos Verse.depth)
    have f := congrArg (· * z.count) e
    dsimp only at f
    rw [Nat.add_mul,Nat.one_mul] at f
    exact f.symm
  rw [Nat.mul_assoc 40]
  omega

def root := Verse.source Verse.P (z.word v)
def selected := iterateSource CTS.next (z.root v) z.chosen

theorem decision : (z.selected v).phase.val=5 ∧ (z.selected v).tape.head?=some v := by
  have d := z.projected v
  change (Track.pick (Lane.even.stride A.B) (Lane.even.offset A.B) _)[_]?=_ at d
  rw [Verse.stride,Verse.offset] at d
  exact Verse.fifth Verse.P _ _ _ _ _ (z.size v) (by unfold count;omega) d

theorem distinct : z.tape false≠z.tape true := by
  intro h
  have f : z.root false=z.root true := congrArg (CTS.initial Verse.machine) h
  have e := (z.decision false).2
  rw [selected,f] at e
  exact Bool.false_ne_true (Option.some.inj (e.symm.trans (z.decision true).2))

end Job

end Rule30.Copper.Oboe
