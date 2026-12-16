import Rule30.CopperGuardField

/-!
FIFO calculation for the first three sweeps of the unchanged
five-appendant source. A third sweep writes X copies first
and ordinary zeros last, so the source survives exactly when
the early field contained a high.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

def queue (a b : Nat) : Tape := List.replicate (5*a) 2++List.replicate (5*b) 3

theorem twos (w : Word) :
    count 1 (blocks w)=⟨1,List.replicate (5*w.count true) 2⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.flatMap_cons,←blocks,count.append,
      show (count 1 (five b)).write=1 by cases b <;> rfl,ih]
    cases b
    · simp [List.count_cons];rfl
    rw [List.count_cons,if_pos (by decide),Nat.mul_succ]
    rfl

theorem threes (w : Word) :
    count 1 (pads w)=⟨1,List.replicate (5*w.count true) 3⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pads,List.flatMap_cons,←pads,count.append,
      show (count 1 (benign b)).write=1 by cases b <;> rfl,ih]
    cases b
    · simp [List.count_cons];rfl
    rw [List.count_cons,if_pos (by decide),Nat.mul_succ]
    rfl

theorem hidden (r : Nat) (x y : Word) :
    count 1 (inner r x y)=⟨1,queue (A x y) (B x y)⟩ := by
  rw [inner,count.append,count.append,twos,twos,
    List.count_eq_zero.mpr (GuardBobbin.noHigh _)]
  change pre (_++[]) (count 1 (pads (high x y)))=_
  rw [threes,List.append_nil]
  rfl

theorem generated (a b r : Nat) (x y : Word) :
    turns (scan 0 (input a b r x y)) 2=⟨4,queue (A x y) (B x y)⟩ := by
  rw [input,transduction,records,count.append,count.append,count.append,twos,
    List.count_eq_zero.mpr (GuardBobbin.noHigh _)]
  change pre ((count 1 (inner r x y)).ones++(count (count 1 (inner r x y)).write
    (blocks (zeros b))).ones) (count (count (count 1 (inner r x y)).write
    (blocks (zeros b))).write (zeros 3))=_
  rw [hidden]
  change pre (queue (A x y) (B x y)++(count 1 (blocks (zeros b))).ones)
    (count (count 1 (blocks (zeros b))).write (zeros 3))=_
  rw [twos,List.count_eq_zero.mpr (GuardBobbin.noHigh _)]
  change pre (queue (A x y) (B x y)++[]) (count 1 (zeros 3))=_
  rw [List.append_nil]
  change State.mk 4 (queue (A x y) (B x y)++[])=_
  rw [List.append_nil]

theorem killed (b : Nat) : send 4 (List.replicate (5*b) 3)=⟨4,[]⟩ := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ,show List.replicate (5*b+5) (3:Digit)=
      [3,3,3,3,3]++List.replicate (5*b) 3 from rfl,send.append]
    change send 4 (List.replicate (5*b) 3)=_
    exact ih

theorem turnsZeros (m b : Nat) :
    send 4 (List.replicate m 2++List.replicate (5*b) 3)=⟨4,List.replicate m 0⟩ := by
  induction m with
  | zero => exact killed _
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,send.cons,show next 4 2=4 from rfl,ih]
    rfl

theorem third (a b r : Nat) (x y : Word) :
    turns (scan 0 (input a b r x y)) 3=⟨4,List.replicate (5*A x y) 0⟩ := by
  rw [turns,generated]
  exact turnsZeros _ _

theorem stop (a b r : Nat) (x y : Word) :
    GuardBobbin.stops (input a b r x y) ↔ true∉x := by
  rw [GuardBobbin.stops,halt,Depth.drop _ 3,third]
  by_cases h : true∈x
  · have f := wide x y h
    have v : Depth.Open (List.replicate (5*A x y) 0) :=
      ⟨by simp;omega,fun d m => by
        rw [(List.mem_replicate.mp m).2];decide⟩
    exact iff_of_false (fun ⟨n,r⟩ => Depth.survives _ v n r) (fun g => g h)
  exact iff_of_true ⟨0,by rw [(empty x y).mpr h];rfl⟩ h

end Rule30.Copper.GuardField
