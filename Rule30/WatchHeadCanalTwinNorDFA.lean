import Rule30.WatchHeadCanalTwinNorSensitive

/-! A transition per input symbol, then one accept-set test.
The tape compiler never evaluates the automaton's state. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Rule30.CyclicScan
open Twin (Bits Code)
open TwinGate.Line (Answers)
set_option Elab.async false

variable {α : Type} (move : Bits → α → Bits) (yes : Bits → Bool)

def finish (yes : Bits → Bool) (q : Bits) : Bits := (!yes q,false)

def tape : List α → Code
  | [] => fun _ => finish yes
  | a::w => fun
    | 0 => fun q => move q a
    | i+1 => tape w i

theorem skip (z : Bits) (a : α) (w : List α) (i : Nat) :
    Twin.eval (tape move yes (a::w)) 0 z (i+1)=Twin.eval (tape move yes w) 0 (move z a) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Twin.eval,ih,Twin.eval,Nat.zero_add,Nat.zero_add,tape]

theorem atLetter (w : List α) (z : Bits) (i : Nat) (l : i≤w.length) :
    Twin.eval (tape move yes w) 0 z i=(w.take i).foldl move z := by
  induction w generalizing i z with
  | nil => rw [show i=0 by simpa using l];rfl
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [skip,List.take_succ_cons,List.foldl_cons]
      exact ih _ _ (by simpa using l)

theorem terminal (w : List α) (z : Bits) :
    Twin.eval (tape move yes w) 0 z (w.length+1)=finish yes (w.foldl move z) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => rw [List.length_cons,skip,ih,List.foldl_cons]

theorem automaton (w : List α) (z : Bits) (e : Row) (n : Nat) :
    let k := w.length+1
    let x := install (tape move yes w) z e k n
    (∀i≤w.length,Shown (run x (157*i)) (location k n i) ((w.take i).foldl move z)) ∧
    Answers (run x) (yes (w.foldl move z)) (date k n) := by
  obtain ⟨a,b,_⟩ := result (tape move yes w) z e (w.length+1) n
  rw [terminal,show accepts (finish yes (w.foldl move z))=yes (w.foldl move z) by
    simp [accepts,finish]] at b
  refine ⟨?_,b⟩
  intro i l
  rw [←atLetter move yes w z i l]
  exact a i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
