import Rule30.PentaTempoScan
import Rule30.PentaTempoMark
import Rule30.PentaTempoShape

/-! The costed paths run on the original binary queue, including the
partial sweep that rotates half of the emitted symbols. -/
namespace Rule30.Penta.Tempo
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {P i j u v : Tape} {p q : Digit} {w : Word} {n B : Nat}

theorem Here.full (h : Here P w p u B) :
    Here P w (send P p u).write (send P p u).ones (B+cost P u) := by
  have t : Here P w p (u++[]) B := by rwa [List.append_nil]
  exact t.prefix (q:=(send P p u).write) (x:=(send P p u).ones) rfl

theorem Flow.play (f : Flow P i j u v n) (e : p::j=i++[q]) (h : Here P w p u B) :
    Here P w q v (B+n) := by
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := f
  induction i generalizing u p B with
  | nil =>
    change [p]=[q] at e
    rw [←(List.cons.inj e).1]
    exact h
  | cons r i ih =>
    rw [act,List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    rw [below,charge,←Nat.add_assoc]
    exact ih h.full e

variable {α : Type} [DecidableEq α] {c : Controller α} {m : α → Bool}
  {h : Nat} {a x y : List α} {S : List α} {b : Bool}

theorem rotate (f : Flow (directory S c m) (home S b) (turnOut S b)
      (tape S c a) (u++tape S c y) (frameBill S true*h + frameBill S false*h))
    (g : Filled S c m true h u x) (k : 0<h)
    (r : Here (directory S c m) w 0 (tape S c a) B) :
    Here (directory S c m) w 0 (tape S c (y++x)) (B+A S*h) ∧
    (line (Binary.source (directory S c m)) w (B+A S*h-7)).head?=some (tag m (y++x)) := by
  have t := f.play (loop S b) r
  simp only [Filled,↓reduceIte] at g
  obtain ⟨e,z,_,j⟩ := g
  obtain ⟨a,s⟩ := j k
  have e' := t.prefix e
  have b' := t.beat (b:=tag m x) s
  have v : B+(frameBill S true*h+frameBill S false*h)+cost (directory S c m) u=B+A S*h := by
    rw [z,A,Nat.add_mul,Nat.add_mul]
    omega
  rw [v] at e' b'
  rw [tapeAdd,tagLast _ _ _ a]
  exact ⟨e',b'⟩

end Rule30.Penta.Tempo
