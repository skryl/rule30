import Rule30.BobbinLogicMemory

/-! A common trigger can retain any length and content. The
controller sees no data-dependent change before release. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {r v : Tape} {t : Nat} {d : Digit}

theorem Armed.before (h : Armed r t d v) (i : Nat) (l : i≤t) :
    ∃y,Armed y (t-i) d v ∧ ∀u : Word,turns (state r t u) i=state y (t-i) u := by
  induction i generalizing r t with
  | zero => exact ⟨_,h,fun _ => rfl⟩
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨y,b,e⟩ := ih h.next.2 (by omega)
      rw [Nat.succ_sub_succ_eq_sub]
      refine ⟨y,b,?_⟩
      intro u
      rw [Nat.add_comm i 1,turns.add,show turns (state r (t+1) u) 1=_ from h.step u,e]


theorem Armed.release (h : Armed r t 2 v) (u : Word) :
    turns (state r t u) (t+1)=⟨3,v++middle u++[0,1]⟩ := by
  obtain ⟨y,b,e⟩ := h.before t (Nat.le_refl _)
  rw [Nat.sub_self] at b e
  rw [turns,e,b.fire]

theorem launched (t : Nat) (u : Word) :
    turns (state (timer t) t u) (t+1)=⟨3,middle u++[0,1]⟩ :=
  (armed t).release u

def tap (w : Word) : Option Bool := w.reverse[1]?

theorem tap.before (r : Tape) : tap (children (r++marker))=some true := by
  have e : 1<(children marker).reverse.length := by decide
  unfold children at e
  rw [tap,children,List.flatMap_append,List.reverse_append,
    List.getElem?_append_left e]
  decide

theorem tap.after (r : Tape) : tap (children (r++[0,1]))=some false := by
  have e : 1<(children [0,1]).reverse.length := by decide
  unfold children at e
  rw [tap,children,List.flatMap_append,List.reverse_append,
    List.getElem?_append_left e]
  decide

theorem tap.initial (r : Word) : tap (r++children marker)=some true := by
  have e : 1<(children marker).reverse.length := by decide
  rw [tap,List.reverse_append,List.getElem?_append_left e]
  decide

def sample (w : Word) (i : Nat) := tap (line source w (stamp w i))

def FirstLow (w : Word) (t : Nat) :=
  (∀i,i≤t+1 → sample w i=some true) ∧ sample w (t+2)=some false

theorem signal (w : Word) (u : Word) (h : Armed r t 2 v)
    (a : scan 0 w=state r t u) (b : tap w=some true) : FirstLow w t := by
  constructor
  · intro i l
    cases i with
    | zero => exact b
    | succ i =>
      obtain ⟨y,_,e⟩ := h.before i (by omega)
      rw [sample,stamp,produced,Fifo.exact,a,e]
      exact tap.before _
  rw [sample,stamp,produced,Fifo.exact,a,h.release]
  exact tap.after _

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
