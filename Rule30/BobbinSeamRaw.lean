import Rule30.BobbinSeamSwitch

/-! A 160-bit literal input and an exact evaluator that takes complete binary sweeps in bulk. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def slot (p : Digit) : Word := List.ofFn (fun i : Digit => decide (i=p))
def slots (x : Tape) : Word := x.flatMap slot
def hole (b : Bool) : Word := [b,false,false,false,false]

def input (a b : Bool) := slots starter++hole a++hole b++slots terminal

theorem layout (a b : Bool) :
    (input a b).length=160 ∧ scan 0 (input a b)=seed 0 (a.toNat+b.toNat) := by
  cases a <;> cases b <;> decide +kernel

theorem literals (a b : Bool) (i : Nat) :
    (input a b)[i]?=if i=75 then some a else if i=80 then some b
      else (input false false)[i]? := by
  have u : (slots starter).length=75 := by decide +kernel
  have v (p : Bool) : (hole p).length=5 := rfl
  simp only [input,List.append_assoc]
  by_cases l : i<75
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      if_neg (by omega),if_neg (by omega)]
  simp only [List.getElem?_append_right (show (slots starter).length≤i by omega),u]
  by_cases d : i<85
  · have f : ∀ p q : Bool,∀ j : Fin 10,
        (hole p++(hole q++slots terminal))[j.val]?=if j.val=0 then some p else
          if j.val=5 then some q else (hole false++(hole false++slots terminal))[j.val]? := by
        decide +kernel
    have k := f a b ⟨i-75,by omega⟩
    dsimp only at k
    simp only [show i-75=0 ↔ i=75 by omega, show i-75=5 ↔ i=80 by omega] at k
    exact k
  simp only [List.getElem?_append_right (show (hole a).length≤i-75 by rw [v];omega),
    List.getElem?_append_right (show (hole false).length≤i-75 by rw [v];omega),v,
    List.getElem?_append_right (show (hole b).length≤i-75-5 by rw [v];omega),
    List.getElem?_append_right (show (hole false).length≤i-75-5 by rw [v];omega),
    if_neg (show i≠75 by omega),if_neg (show i≠80 by omega)]

def look : Nat → Nat → Nat → Word → Option Word
  | 0,_,_,_ => none
  | fuel+1,d,k,v =>
    if k≤v.length then some (v.drop k++children (scan (phase d) (v.take k)).ones)
    else look fuel (d+v.length) (k-v.length) (children (scan (phase d) v).ones)

theorem look.shift {d : Nat} (e : phase t=phase d) (g : line source w t=w') {fuel : Nat} {v : Word}
    (a : look fuel d k w'=some v) : line source w (t+k)=v := by
  induction fuel generalizing t d k w' with
  | zero => cases a
  | succ fuel ih =>
    rw [look] at a
    split at a
    next l =>
      have h := sweep (w:=w) (t:=t) (x:=w'.take k) (y:=w'.drop k)
        (g.trans (List.take_append_drop _ _).symm)
      rw [List.length_take,Nat.min_eq_left l,e] at h
      exact h.trans (Option.some.inj a)
    next l =>
      have h := produced w t
      rw [read,g,e] at h
      have p : phase (t+w'.length)=phase (d+w'.length) := by rw [←scan.write,←scan.write,e]
      have r := ih p h a
      rwa [show t+w'.length+(k-w'.length)=t+k by omega] at r

theorem look.correct (g : line source w t=w') {fuel : Nat} {v : Word}
    (a : look fuel t k w'=some v) : line source w (t+k)=v := look.shift rfl g a

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
