import Rule30.ForwardLoomBobbinScaleCode

/-! Compose consecutive phase traces, including the two alternatives
where the last write phase is genuinely data-dependent. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

variable {p q : Digit} {a u v i j : Tape}

theorem closes (h : p::act a i=i++[q]) :
    turns ⟨p,a⟩ i.length=⟨q,below a i⟩ := by
  induction i generalizing a p with
  | nil =>
    change [p]=[q] at h
    rw [(List.cons.inj h).1]
    rfl
  | cons r i ih =>
    rw [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [List.length_cons,Nat.add_comm,turns.add,below]
    exact ih h

theorem joined (h : act a i=j) (g : p::act u j=i++[q]) :
    turns ⟨p,a++u⟩ i.length=⟨q,below a i++below u j⟩ := by
  have f : p::act (a++u) i=i++[q] := by rw [Action.append,h,g]
  rw [closes f,Action.below.product,h]

theorem copies (g : act u i=i ∧ below u i=v) (n : Nat) :
    act (rep u n) i=i ∧ below (rep u n) i=rep v n := by
  induction n with
  | zero =>
    refine ⟨Action.none _,?_⟩
    change below [] i=[]
    clear g
    induction i with
    | nil => rfl
    | cons p i ih => exact ih
  | succ n ih =>
    rw [rep,rep,Action.append,Action.below.product,g.1,g.2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def lead : Tape := [3,2,4,4,4,4,4,0,0]
def block : Tape := [1,1,2,2,1,2,2,3,3,2,3,3,4,4,3,4,4,0,0,4,0,0,1,1,0]
def remnant : Tape := [1,1,2,2,1,2,2,3,3,2]
def beginAt (a : Tape) := code 4 lead a

theorem group : act (unary 5) lead=lead ∧ below (unary 5) lead=block := by
  apply pass.sound
  decide +kernel

theorem Front.large {a z : Tape} (h : Front 4 z lead a) (n : Nat) :
    turns (start z (5*n)) 9=⟨0,a++rep block n⟩ := by
  have f : unary (5*n)=rep (unary 5) n := Action.rep.mul _ _ _
  have c := copies group n
  unfold start
  rw [f,show 9=lead.length by rfl,h.run c.1,c.2]
  rfl

theorem Front.small {a z : Tape} (h : Front 4 z lead a) :
    turns (start z 2) 9=⟨2,a++remnant⟩ := by
  have g : 4::act (unary 2) lead=arrival 4 lead++[2] ∧
      below (unary 2) lead=remnant := by decide +kernel
  have z := joined h.first g.1
  rw [h.last,g.2] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
