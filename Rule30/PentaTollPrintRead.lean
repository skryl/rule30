import Rule30.PentaTollPrintTail

/-! Project three consecutive complete raw tapes from the
chronologically interleaved records. The variable-length fields
use their own physical status bit at fixed column 33. -/
namespace Rule30.Penta.Toll.Chart.Two
open Rule30.Penta.Slant
open Slant.Difference (control packet diff finish finalWrite sourceWord)
open Rule30.HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def read0 (v : Word) := v.take 24
def read1 (v : Word) := (v.drop 24).take 18
def bit (v : Word) := v[33]?.getD false
def count (v : Word) := if bit v then 8 else 10
def read2 (v : Word) := (v.drop 42).take (count v)
def readH (v : Word) := (v.drop 52).take 6
def readK (v : Word) := (v.drop 58).take (count v-6)

def commands (x : Row) (n : Nat) := (book x n).flatMap read0 ++ (panel x n).take 26
def firstWrite (x : Row) (n : Nat) := (book x n).flatMap read1 ++ (panel x n).drop 26
def secondWrite (x : Row) (n : Nat) :=
  (book x n).flatMap read2 ++ (panel x (n+1)).take 18

theorem groups (p : Pair) :
    let v := written masks p
    read0 v=control p ∧ read1 v=packet p ∧ read2 v=nextWrite p ∧
    readH v=highs1 p ∧ readK v=highs2 p ∧ bit v=diff p := by
  obtain ⟨a,b,c,d,e,g⟩ := parts p
  have q : bit (written masks p)=diff p := by rw [bit,g];rfl
  have l : count (written masks p)=width p := by rw [count,q];rfl
  exact ⟨a,b,by rw [read2,l,c],d,by rw [readK,l,e],q⟩

theorem sweeps (s : Difference.Data) :
    let w := sourceWord s
    let x := install w
    let n := s.length
    commands x n=w ∧
    firstWrite x n=tape w w.length ∧
    secondWrite x n=tape w (w.length+(tape w w.length).length) ∧
    (book x n).flatMap readH=s.flatMap highs1 ∧
    (book x n).flatMap readK=s.flatMap Difference.compress := by
  dsimp only
  rw [encoded,commands,firstWrite,secondWrite,body,(ends s).1,(ends s).2,
    secondSweep,Difference.sweepOne]
  simp only [List.flatMap_map]
  rw [show (fun p => read0 (written masks p))=control from funext (fun p => (groups p).1),
    show (fun p => read1 (written masks p))=packet from funext (fun p => (groups p).2.1),
    show (fun p => read2 (written masks p))=nextWrite from funext (fun p => (groups p).2.2.1),
    show (fun p => readH (written masks p))=highs1 from funext (fun p => (groups p).2.2.2.1),
    show (fun p => readK (written masks p))=Difference.compress from funext
      (fun p => (groups p).2.2.2.2.1.trans (size p).2.2)]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Rule30.Penta.Toll.Chart.Two
