import Rule30.PentaTernWires

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

omit [DecidableEq Q] in
theorem join (f : Points Q) (j n m : Nat) :
    slide f j (n+m)=slide f j n ++ slide f (j+n) m := by
  induction n generalizing j with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add,slide,slide,ih,List.cons_append,show j+1+n=j+n.succ by omega]

def Heard (p : Program Q) (S : List (Label Q)) (f : Points Q) (j n : Nat) :=
  ∃i,i<n ∧ flag p S f (j+i)=true

theorem heardStep (p : Program Q) (S : List (Label Q)) (f : Points Q) (j n : Nat) :
    Heard p S f j (n+1) ↔ flag p S f j=true ∨ Heard p S f (j+1) n := by
  constructor
  · rintro ⟨_|i,l,g⟩
    · exact Or.inl g
    right
    exact ⟨i,by omega,by rwa [show j+1+i=j+i.succ by omega]⟩
  rintro (e|⟨i,l,g⟩)
  · exact ⟨0,by omega,e⟩
  exact ⟨i+1,by omega,by rwa [show j+(i+1)=j+1+i by omega]⟩

theorem once (h : Covers S) (g : Wired p S s₀ f) (j : Nat)
    (d : (f j).2=bit a) (r : Ready (f j).1 (phase q)) :
    Ready (f (j+1)).1 (phase (next p q a)) ∧
    slide f ((start s₀).length+3*j) 3=(three p q a).map bit ∧
    flag p S f j=alarm p q a := by
  simp only [g.advance,g.delay,flag,out,d]
  exact gate h p a r


end Rule30.Penta.Tern
