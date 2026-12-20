import Rule30.BobbinLogicTailResonanceOrder

/-! An ordinary register of highs at residue 1 gains one every three
sweeps. Its timing is supplied entirely by an independent suffix of
the same binary word. The first cursor change rewrites the whole
accumulated register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
open Action (rep below)
open Drift (flat ones Sends)
set_option Elab.async false
set_option maxHeartbeats 700000

def marker (n : Nat) : Digit := if n%3=0 then 2 else if n%3=1 then 0 else 4
def bank (x n : Nat) := ones (x+n/3)++[marker n]
def rest (c : Tape) (n : Nat) := below c (flat n)
def quiet (c : Tape) (n : Nat) := Action.act c (flat n)=flat n
def delta (c : Tape) (n : Nat) := charge (rest c n)
def raw (x : Nat) (c : Tape) := Energy.literal 4 (bank x 0++c)

theorem nextBank (x n : Nat) : send 4 (bank x n)=⟨4,bank x (n+1)⟩ := by
  rw [bank,bank,send.append,Drift.first]
  change pre (ones (x+n/3)) (send 4 [marker n])=_
  by_cases h : n%3=0
  · rw [show marker n=2 by simp [marker,h],
      show marker (n+1)=0 by simp [marker,show (n+1)%3=1 by omega],
      show (n+1)/3=n/3 by omega]
    rfl
  by_cases g : n%3=1
  · rw [show marker n=0 by simp [marker,g],
      show marker (n+1)=4 by simp [marker,show (n+1)%3=2 by omega],
      show (n+1)/3=n/3 by omega]
    rfl
  rw [show marker n=4 by simp [marker,g,h],
    show marker (n+1)=2 by simp [marker,show (n+1)%3=0 by omega],
    show x+(n+1)/3=x+n/3+1 by omega,
    ones,ones,List.replicate_succ',List.append_assoc]
  rfl

theorem grows (x n : Nat) : Sends (flat n) (bank x 0) (flat n) (bank x n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Drift.flat.add]
    exact ih.thenRun (Sends.row (nextBank _ _))

theorem held (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) :
    read (raw x c) (stamp (raw x c) n)=⟨4,bank x n++rest c n⟩ := by
  have a : 4::Action.act c (flat n)=flat n++[4] := by
    rw [show Action.act c (flat n)=flat n from h]
    exact (List.replicate_succ (a:=(4:Digit)) (n:=n)).symm.trans List.replicate_succ'
  have z := Fifo.Scale.joined (grows x n).1 a
  rw [(grows x n).2,flat,List.length_replicate] at z
  rw [Fifo.exact,raw,Energy.install]
  exact z

theorem silent (x k n : Nat) (w : Tape) (t : Nat) (b : t≤3*k/2) :
    let y := raw x (rep w (5^k*n))
    read y (stamp y t)=⟨4,bank x t++rest (rep w (5^k*n)) t⟩ := by
  exact held x (multiples w (flat t) k n (by simpa [flat] using b))

theorem contact (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) :
    read (raw x c) (stamp (raw x c) (n+1))=⟨4+delta c n,bank x (n+1)++rest c (n+1)⟩ := by
  rw [Fifo.exact,turns,←Fifo.exact,held x h]
  change send 4 (bank x n++rest c n)=_
  rw [send.append,nextBank]
  have d : rest c (n+1)=(send 4 (rest c n)).ones := by
    rw [rest,Drift.flat.add,Action.below.append];rfl
  rw [d,pre]
  exact congrArg (fun i => State.mk i (bank x (n+1)++(send 4 (rest c n)).ones))
    (Action.translate (rest c n) 4)

theorem copies (q : Digit) (k : Nat) :
    send q (ones k)=⟨q,List.replicate k (q+2)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ones,List.replicate_succ,send.cons]
    change pre [q+2] (send q (ones k))=_
    rw [ih,List.replicate_succ]
    rfl

def tail (c : Tape) (n : Nat) :=
  send (4+delta c n) (marker (n+1)::rest c (n+1))

theorem rewrite (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) :
    read (raw x c) (stamp (raw x c) (n+2))=
      pre (List.replicate (x+(n+1)/3) (1+delta c n)) (tail c n) := by
  rw [Fifo.exact,turns,←Fifo.exact,contact x h]
  change send (4+delta c n) (bank x (n+1)++rest c (n+1))=_
  rw [bank,List.append_assoc,send.append,copies]
  have z (e : Digit) : 4+e+2=1+e := by decide +revert
  simp only [z,tail,List.singleton_append]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
