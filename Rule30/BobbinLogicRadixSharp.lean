import Rule30.BobbinLogicRadixDelay

/-! The phase-tree exponent is necessary even for a single
write-cursor observation at a fixed autonomous sweep date. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act rep)
open Branch (rank)
set_option Elab.async false

theorem echo {p q : Digit} {u v s : Tape} (e : p::act u s=s++[q])
    (a : ∀i,i≤s.length →
      (turns ⟨p,u⟩ i).write=(turns ⟨p,v⟩ i).write) : act u s=act v s := by
  induction s generalizing p u v with
  | nil => rfl
  | cons i s ih =>
    rw [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,c⟩ := e
    have j : (send p u).write=(send p v).write := a 1 (by simp)
    rw [act,act,←j]
    apply congrArg (List.cons _)
    apply ih (p:=(send p u).write) c
    intro m l
    have f := a (1+m) (by simp;omega)
    rw [turns.add,turns.add] at f
    change (turns (send p u) m).write=(turns (send p v) m).write at f
    have g : (⟨(send p u).write,(send p v).ones⟩ : State)=send p v := by rw [j]
    rw [g]
    exact f

theorem inject {u s t : Tape} (l : t.length=s.length) (h : act u s=act u t) : s=t := by
  have a := (Action.inverse u s _ rfl).1
  have b := (Action.inverse u t _ l).1
  rw [Action.append,h] at a
  rw [Action.append] at b
  exact a.symm.trans b

theorem complete {t d : Nat} (h : Uniform t d) (w s : Tape) (l : s.length=t) :
    act (rep w d) s=s := by
  cases s with
  | nil => rfl
  | cons p s =>
    let v := Recover.code (p::s) (s++[p]) []
    let x : Register := ⟨p,[],w,v⟩
    have a : p::act v (p::s)=(p::s)++[p] := by
      have b := (Recover.realizes (p::s) (s++[p]) [] (by simp)).1
      rw [show act v (p::s)=_ from b];rfl
    have g : act v (p::s)=act (rep w d++v) (p::s) := by
      apply echo a
      intro i e
      have b := (h.earlier (Nat.le_trans e (Nat.le_of_eq l)) x 0).symm
      rw [Nat.zero_add] at b
      exact b
    rw [Action.append] at g
    exact (inject (Action.length ..) g).symm

theorem sharp (t d : Nat) : Uniform t d ↔ 5^rank t ∣ d := by
  constructor
  · intro h
    exact (Branch.sharp t d).mp (complete h)
  rintro ⟨m,rfl⟩ x n
  obtain ⟨y,h⟩ := affine x t n
  have b := h 0
  rw [Nat.mul_zero,Nat.add_zero] at b
  rw [h m,b];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
