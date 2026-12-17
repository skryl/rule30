import Rule30.BobbinShuntCard

/-! Each routed high has a low on its left, even across a packet boundary. The high-register producer also has one on its right. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


open Ring (Route sendAt)

variable {x w : Word} {t k j m : Nat}

theorem tailLow (v : Tape) (h : 0<(children v).length) :
    (children v)[(children v).length-1]?=some false := by
  induction v with
  | nil => contradiction
  | cons d v ih =>
    have f : (birth d)[(birth d).length-1]?=some false := by clear h;revert d;decide
    change 0<(birth d++children v).length at h
    change (birth d++children v)[(birth d++children v).length-1]?=_
    cases e : children v with
    | nil => simpa only [List.append_nil] using f
    | cons a r =>
      have g := ih (by rw [e,List.length_cons];omega)
      rw [e,List.length_cons] at g
      rw [List.length_append,List.length_cons,List.getElem?_append_right (by omega)]
      exact (congrArg (fun u => (a::r)[u]?) (show (birth d).length+(r.length+1)-1-
        (birth d).length=r.length+1-1 by omega)).trans g

theorem before (g : line source x t=w) (a : w[k]?=some true)
    (b : tally (phase t) (w.take k)=m) (h : 0<m) :
    field x (t+w.length+(m-1))=some false := by
  obtain ⟨r,l,q⟩ := Ring.mark a
  have f := sweep (g.trans r)
  rw [l,List.cons_append] at f
  let u := children (scan (phase t) (w.take k)).ones
  change u.length=m at b
  have c : line source x (t+k+1)=w.drop (k+1)++u++birth (phase (t+k)) := by
    rw [HiddenTile.Ivy.Fifo.tick,f,show HiddenTile.Ivy.Fifo.table source (t+k)=
      birth (phase (t+k)) from rfl]
    rfl
  rw [List.append_assoc] at c
  have d := sweep c
  rw [show t+k+1+(w.drop (k+1)).length=t+w.length by omega,List.append_assoc] at d
  rw [peek d _ (by rw [List.length_append,b];omega),List.getElem?_append_left (by omega),←b]
  exact tailLow _ (by rw [←b] at h;exact h)

structure Pulse (x : Word) (t u m : Nat) : Prop where
  route : Route x t u m
  left : field x (u+(m+child (phase t)-1))=some false
  top : field x (u+(m+child (phase t)))=some true
  right : phase t≠4 → field x (u+(m+child (phase t)+1))=some false

theorem relay (g : line source x t=w) (a : w[k]?=some true)
    (b : tally (phase t) (w.take k)=m) (h : 0<m+child (phase (t+k)))
    (e : phase (t+k)≠3) :
    Pulse x (t+k) (t+w.length) m := by
  have q := sendAt g a b
  have checks : ∀p : Digit,p≠3 →
      (birth p)[child p]?=some true ∧
      (0<child p → (birth p)[child p-1]?=some false) ∧
      (p≠4 → (birth p)[child p+1]?=some false) := by decide
  obtain ⟨r,s,u⟩ := checks _ e
  refine ⟨q,?_,q.read r,?_⟩
  · by_cases v : 0<child (phase (t+k))
    · rw [show m+child (phase (t+k))-1=m+(child (phase (t+k))-1) by omega]
      exact q.read (s v)
    rw [show child (phase (t+k))=0 by omega,Nat.add_zero]
    exact before g a b (by omega)
  intro z
  rw [Nat.add_assoc m]
  exact q.read (u z)


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
