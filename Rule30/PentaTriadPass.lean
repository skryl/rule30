import Rule30.PentaTriadProgram

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

/-- The flag records whether there was a reporting slot.
The machine need only report at that slot. -/
structure Result (Q : Type) where
  last : Bool
  out : Word Q
  high : Bool

def prepend (p : Program Q) (a : Token Q) (q : Bool) (e : Result Q) : Result Q :=
  ⟨e.last,emit p q a ++ e.out, (alert p a && !q) || e.high⟩

def read (p : Program Q) : Bool → Word Q → Result Q
  | q,[] => ⟨q,[],false⟩
  | q,a::w => prepend p a q (read p (xor q (toggle p a)) w)

def Pass (p : Program Q) (q : Bool) (u : Word Q) (t : Bool) (v : Word Q) :=
  read p q u=⟨t,v,false⟩

theorem Pass.nil (p : Program Q) (q : Bool) : Pass p q [] q [] := rfl

theorem unit (h : alert p a=false) (q : Bool) :
    Pass p q [a] (xor q (toggle p a)) (emit p q a) := by
  simp [Pass,read,prepend,h]

theorem append (p : Program Q) (u w : Word Q) (q : Bool) :
    read p q (u++w)=
      let l := read p q u
      let r := read p l.last w
      ⟨r.last,l.out++r.out,l.high || r.high⟩ := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,read,ih,prepend,List.append_assoc,Bool.or_assoc]


theorem Pass.thenDo (h : Pass p q u t v) (g : Pass p t w b y) :
    Pass p q (u++w) b (v++y) := by
  unfold Pass at *
  rw [append,h]
  simp only [g,Bool.or_self]

theorem Pass.prepend (h : Pass p q [a] t v) (g : Pass p t w b y) :
    Pass p q (a::w) b (v++y) := h.thenDo g

def Live (p : Program Q) (L : Counter.Tape Q) :=
  ∀a∈L,∃i r c,a=current i r c ∧ p i≠.halt

theorem active (h : p i≠.halt) (r : Bool) (c : Cell) :
    alert p (base (current i r c))=false := by
  rw [alert]
  cases f : p i <;> first | rfl | contradiction

theorem entered (h : p i≠.halt) (r : Bool) (c : Cell)
    (l : (controller p).ok q (current i r c)=true) :
    Pass p q [base (current i r c)] ((controller p).move q (current i r c))
      (encoded ((controller p).output q (current i r c))) := by
  have f := unit (active h r c) q
  rw [emit,active h,if_neg (by decide),toggle,switch (Counter.first i r c (p i)) q l] at f
  exact f


end Rule30.Penta.Triad
