import Rule30.BobbinLogicTailTrioController
import Rule30.BobbinLogicTailTrioEnd

/-! The last generated state can itself select an arbitrary
continuation, without a state reader. An application folds a word
through an arbitrary finite binary transition table. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {h k : Nat} {p : Table h k} {n x y : Nat} {q r w : Word}

theorem Runs.last (t : Runs p n q x r y w) : r.length=h := by
  induction t with
  | done l => exact l
  | more _ _ ih => exact ih

def continuation (h : Nat) (f : Word → Tape) :=
  menu (h+1) (fun u => f u.tail)

def launch (p : Table h k) (n : Nat) (f : Word → Tape) (q : Word) (x : Nat) :=
  seed (supply p n) q x (later (period h k*n) (continuation h f))

def elapsed (h k n : Nat) := 100*period h k*n + 100*(h+1)

theorem handoff (t : Runs p n q x r y w) (f : Word → Tape) :
    let a := launch p n f q x
    read a (stamp a (elapsed h k n))=board (f r) y := by
  have e := finish t (continuation h f)
  dsimp only at e ⊢
  rw [Fifo.exact] at e
  rw [Fifo.exact,launch,elapsed,turns.add,e,← t.last]
  exact reveal r y (chooseWord _ (fun u => f u.tail) (bits r) rfl)

theorem exhaust (t : Runs p n q x r 0 w) (accept : Word → Bool) :
    (∃j, line Bobbin.source (launch p n (fun s => Branch.answer (accept s)) q x) j=[]) ↔
      accept r=true := by
  have e := handoff t (fun s => Branch.answer (accept s))
  dsimp only at e
  rw [Fifo.exact,launch,seed] at e
  have z (v : Tape) (a : Nat) : scan 0 (Trio.tape v a)=board v a := Energy.install _ _
  rw [z] at e
  exact Branch.iff_answer ⟨_,e⟩

/-- The first bit is the low digit. The untouched suffix can be any
natural number. -/
def numeral (x : Nat) : Word → Nat
  | [] => x
  | b::s => 5*numeral x s+digit (index b)

structure Automaton (h : Nat) where
  update : Word → Bool → Word
  width : ∀q b,(update q b).length=h

def scanner (d : Automaton h) : Table h 0 :=
  fun q b => ⟨d.update q b,d.width q b,⟨⟨0,0,0⟩,0⟩,by decide⟩

theorem fold (d : Automaton h) (q : Word) (l : q.length=h) (v : Word) (x : Nat) :
    ∃w, Runs (scanner d) v.length q (numeral x v) (v.foldl d.update q) x w := by
  induction v generalizing q with
  | nil => exact ⟨[],.done l⟩
  | cons b v ih =>
    obtain ⟨s,g⟩ := ih _ (d.width q b)
    have t : Factor.eval (scanner d q b).op (numeral x v)=numeral x v := by
      change 1*numeral x v+0=numeral x v
      rw [Nat.one_mul,Nat.add_zero]
    rw [←t] at g
    exact ⟨_,.more (b:=b) (x:=numeral x v) l g⟩

theorem applyWord (d : Automaton h) (q : Word) (l : q.length=h) (v : Word)
    (x : Nat) (f : Word → Tape) :
    let a := launch (scanner d) v.length f q (numeral x v)
    read a (stamp a (elapsed h 0 v.length))=board (f (v.foldl d.update q)) x := by
  obtain ⟨_,g⟩ := fold d q l v x
  exact handoff g f

theorem accepts (d : Automaton h) (q : Word) (l : q.length=h) (v : Word)
    (accept : Word → Bool) :
    (∃j, line Bobbin.source (launch (scanner d) v.length
      (fun s => Branch.answer (accept s)) q (numeral 0 v)) j=[]) ↔
      accept (v.foldl d.update q)=true := by
  obtain ⟨_,g⟩ := fold d q l v 0
  exact exhaust g accept

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
