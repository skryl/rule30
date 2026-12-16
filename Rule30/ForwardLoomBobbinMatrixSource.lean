import Rule30.ForwardLoomBobbinMatrixSignal
import Rule30.ForwardLoomBobbinChain

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Fifo (scan State Tape Digit turns turn send drains)

/-! Seven sweeps suffice to classify a five-bit block at write
position four. The two infinite branches are a closed alphabet and
a two-cycle. A silent suffix of any length is erased in sweep one. -/

def bits (m : Mask) : Word := List.ofFn fun j : Fin 5 => mark m j.val
def start (m : Mask) : State := ⟨4,(scan 0 (bits m)).ones⟩
def steps (m : Mask) := [
    0,0,0,0,0,0,0,0,1,5,1,6,1,5,1,6,
    0,0,0,0,0,0,0,0,4,7,6,5,5,5,6,5][m.val]!
def inspectState (m : Mask) := turns (start m) (steps m)

set_option maxRecDepth 9000
set_option maxHeartbeats 40000000

theorem classify : ∀m : Mask,let s := inspectState m
    if gate m then s.ones=[] else
      s.ones≠[] ∧ ((s.write=4 ∧ 3∉s.ones) ∨ turns s 2=s) := by
  have h : ∀m : Mask,let s := Fifo.Chain.advance (start m) (steps m)
    if gate m then s.ones=[] else
      s.ones≠[] ∧ ((s.write=4 ∧ 3∉s.ones) ∨ Fifo.Chain.advance s 2=s) := by
    decide +kernel
  simp only [Fifo.Chain.advance.eq] at h
  exact h

theorem staysEmpty {s : State} (z : s.ones=[]) (n : Nat) : (turns s n).ones=[] := by
  induction n with
  | zero => exact z
  | succ n ih => rw [turns,Fifo.turn,ih,send.nil]

theorem advance (s : State) (k : Nat) : drains (turns s k) ↔ drains s := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨k+n,by rw [turns.add];exact h⟩
  rintro ⟨n,h⟩
  exact ⟨n,by rw [←turns.add,Nat.add_comm,turns.add];exact staysEmpty h k⟩

theorem loop {s : State} (p : turns s 2=s) (l : s.ones≠[]) : ¬drains s := by
  rintro ⟨k,h⟩
  have a : turns s (k*2)=s := by
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.succ_mul,turns.add,ih,p]
  have b := staysEmpty h k
  rw [←turns.add,←Nat.mul_two,a] at b
  exact l b

theorem truth (m : Mask) : drains (start m) ↔ gate m=true := by
  rw [←advance _ (steps m)]
  have a := classify m
  change drains (inspectState m) ↔ _
  dsimp only at a
  split at a
  next e => exact iff_of_true ⟨0,a⟩ e
  next e =>
    apply iff_of_false _ e
    rcases a with ⟨l,⟨z,r⟩|p⟩
    · have h : inspectState m=⟨4,(inspectState m).ones⟩ :=
        congrArg (fun q => State.mk q (inspectState m).ones) z
      rw [h]
      rintro ⟨k,b⟩
      exact Fifo.Depth.survives _ ⟨l,fun _ g v => r (v ▸ g)⟩ k b
    exact loop p l

def form (j : Nat) (m : Mask) (v : Word) :=
  List.replicate (5*j) false ++ bits m ++ v
def padding (v : Word) := v.length%5=4 ∧
  ∃r,(scan 0 v).ones=List.replicate (5*r) 3

theorem blank (j : Nat) (w : Word) :
    scan 0 (List.replicate (5*j) false ++ w)=scan 0 w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm,←List.replicate_append_replicate,List.append_assoc]
    exact ih

theorem trailing (q : Digit) (r : Nat) : send q (List.replicate (5*r) 3)=⟨q,[]⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,←List.replicate_append_replicate,send.append,ih]
    have a : ∀p : Digit,send p (List.replicate 5 3)=⟨p,[]⟩ := by decide +kernel
    exact a q

theorem erased {v : Word} (a : padding v) (j : Nat) (m : Mask) :
    turn (scan 0 (form j m v))=turn (start m) := by
  obtain ⟨h,r,e⟩ := a
  have d : (scan 0 v).write=4 := by
    rw [show (0:Digit)=Fifo.phase 0 from rfl,Fifo.scan.write,Nat.zero_add]
    exact Fin.ext h
  have c : (scan 0 (bits m)).write=0 := by
    rw [show (0:Digit)=Fifo.phase 0 from rfl,Fifo.scan.write,bits,List.length_ofFn]
    rfl
  rw [form,List.append_assoc,blank,scan.append,c,Fifo.turn,Fifo.pre]
  dsimp only
  rw [d,e,send.append,trailing,Fifo.pre,List.append_nil]
  rfl

theorem fates {v : Word} (a : padding v) (j : Nat) (m : Mask) :
    Port.drains (form j m v) ↔ gate m=true := by
  rw [Port.drains,Fifo.halt,←advance _ 1,show turns (scan 0 (form j m v)) 1=turns (start m) 1
    from erased a j m,advance,truth]

end Rule30.ForwardLoom.Bobbin.Matrix
