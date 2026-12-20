import Rule30.GridRevisitVisitLogicGate

/-!
Both the zero contact and the resulting latch are causal inputs to the
third digit. Complementing either site on its own reverses that digit.
-/
namespace Rule30.Grid.Revisit.Visit.Logic
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}

def edit (x : Tape) (n t r : Nat) :=
  RingScan.replace (steps x t) (n+r) (!(steps x t (n+r)))

theorem flipSix {m : Nat} (g : Six (drop x n) m) (r : Nat) :
    Six (drop (edit x n 0 r) n) (m ^^^ 2^r) := by
  intro k l
  have e := g k l
  rw [drop] at e
  unfold edit
  rw [steps,drop,RingScan.replace,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases f : k=r
  · subst r
    simp [e]
  simp [e,f,Ne.symm f]

def remnant (t d : Nat) := ((under.drop t).take d).reverse

theorem evalEdit (hn : 2≤n) (h : Both x n 0 q b a)
    (t r d : Nat) (l : t+d≤19) :
    steps (edit x n t r) d (n+5) =
      (Repeat.manyBits (remnant t d)
        (Repeat.manyBits (lead t) (chunk q b (a%8)) ^^^ 2^r)).testBit 5 := by
  have e : Future x n ((lead t).reverse++under.drop t) := by
    rw [lead,List.reverse_reverse,List.take_append_drop]
    exact h.1.mark.future
  have p := (Live.split e).2
  rw [show (lead t).length=t by
    rw [lead,List.length_reverse,List.length_take,show under.length=19 by rfl];omega] at p
  have z := truncate (n:=n) (u:=under.drop t) (v:=(remnant t d).reverse) (x:=steps x t)
    ⟨p⟩ ⟨(under.drop t).drop d,by rw [remnant,List.reverse_reverse,List.take_append_drop]⟩
  have f := Stage.Race.Guard.agree (y:=edit x n t r) hn z.future
    (fun j e => by simp [edit,RingScan.replace,show j≠n+r by omega])
  rw [Future,List.reverse_reverse,show (remnant t d).reverse.length=d by
    simp only [remnant,List.length_reverse,List.length_take,List.length_drop,show under.length=19 by rfl]
    omega] at f
  change drop (steps (edit x n t r) d) n 5=_
  rw [Repeat.before,f]
  exact ((flipSix (entry h t (by omega)) r).feed _ 5 (by decide))

theorem contact (hn : 2≤n) (h : Both x n 0 q b a) :
    steps (edit x n 6 1) 8 (n+5)=(!steps x 14 (n+5)) := by
  have w := entry h 14 (by decide) 5 (by decide)
  rw [drop] at w
  rw [evalEdit hn h 6 1 8 (by decide),w]
  have e : ∀q b, ∀j : Fin 8,
      (Repeat.manyBits (remnant 6 8)
        (Repeat.manyBits (lead 6) (chunk q b j) ^^^ 2^1)).testBit 5 =
        (!(Repeat.manyBits (lead 14) (chunk q b j)).testBit 5) := by decide +kernel
  exact e q b ⟨a%8,by omega⟩

theorem write (hn : 2≤n) (h : Both x n 0 q b a) :
    steps (edit x n 12 4) 2 (n+5)=(!steps x 14 (n+5)) := by
  have w := entry h 14 (by decide) 5 (by decide)
  rw [drop] at w
  rw [evalEdit hn h 12 4 2 (by decide),w]
  have e : ∀q b, ∀j : Fin 8,
      (Repeat.manyBits (remnant 12 2)
        (Repeat.manyBits (lead 12) (chunk q b j) ^^^ 2^4)).testBit 5 =
        (!(Repeat.manyBits (lead 14) (chunk q b j)).testBit 5) := by decide +kernel
  exact e q b ⟨a%8,by omega⟩

end Rule30.Grid.Revisit.Visit.Logic
