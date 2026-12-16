
import Rule30.CopperGuardPierTrial
import Rule30.DoubleRelayBobbinTrackFiring

/-!
A local-step input consists of equal-width data blocks followed by
a last block. Each data block starts with a zero. The bit at such
a boundary will cause a generated high in the second generation.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track (Alphabet Controller Sym mark Z)

theorem header {α : Type} (a : Alphabet α) (c : Controller α)
    (b : Bool) (x : α) (w : List (Sym α)) :
    (a.raw c (.cell b x::w))[0]?=some false := by
  have g := a.positive (s:=.cell b x) (by intro h;cases h)
  rw [Alphabet.raw,Alphabet.tape_cons,Alphabet.block,Track.frame]
  have e : Z (a.place (.cell b x))=false::Z (a.place (.cell b x)-1) := by
    unfold Z
    rw [←List.replicate_succ,Nat.sub_add_cancel g]
  rw [e]
  rfl

theorem local_bit {α : Type} (a : Alphabet α) (c : Controller α)
    (b : Bool) (w : List α) (m : ∀x∈w,c.kind x=.localStep)
    (k : Nat) (l : k<w.length) :
    (a.raw c (mark b w ++ [.last]))[k*((a.program c).length+16*a.B)]?=some false := by
  induction w generalizing b k with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons x w ih =>
    rw [show mark b (x::w)=.cell b x::mark false w by cases w <;> rfl,List.cons_append]
    cases k with
    | zero =>
      rw [Nat.zero_mul]
      exact header _ _ _ _ _
    | succ k =>
      have q : (a.block c (a.program c) (.cell b x)).length=(a.program c).length+16*a.B := by
        rw [Alphabet.block_length,Track.width,m x (.head _)]
        rfl
      rw [Alphabet.raw,Alphabet.tape_cons,Nat.succ_mul,List.getElem?_append_right
        (by rw [q];omega),q,Nat.add_sub_cancel]
      exact ih false (fun v h => m v (.tail _ h)) k (Nat.lt_of_succ_lt_succ l)

theorem binary_bit {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Two.stopped p s) (k : Nat)
    (l : k<Weave.Counter.width (Weave.Counter.level s)) :
    (Track.Binary.word p s)[k*((Track.Binary.payload p).length+
      16*(Weave.Counter.Small.symbols n).B)]?=some false := by
  let w := Weave.Counter.Small.input s
  have len : w.length=Weave.Counter.width (Weave.Counter.level s) := by
    rw [show w=Weave.Counter.Small.input s from rfl,Weave.Counter.Small.input,List.length_map,
      Weave.Counter.compact,Weave.Counter.length]
  have mode (v : Weave.Counter.Small.Letter (Fin n)) (m : v∈w) :
      (Weave.Counter.Small.machine p).kind v=.localStep := by
    have r := List.mem_map_of_mem (f:=Weave.Counter.Small.expand) m
    rw [show w=Weave.Counter.Small.input s from rfl,Weave.Counter.Small.start,
      Weave.Counter.compact,Weave.Counter.encode,Weave.Counter.pack,Weave.Index.array] at r
    obtain ⟨j,_,e⟩ := List.mem_map.mp r
    change Weave.Counter.kind p (Weave.Counter.Small.expand v)=_
    rw [←e]
    change (if Weave.Counter.stopping p s.pc then Track.Kind.halt else Track.Kind.localStep)=_
    rw [if_neg (fun a => h ((Weave.Counter.halting p s).mp a))]
  exact local_bit (Weave.Counter.Small.symbols n) (Weave.Counter.Small.machine p)
    true w mode k (by rwa [len])

end Rule30.Copper.GuardBoundary
