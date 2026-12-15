import Rule30.TransitBracketAll

/-!
Every marked cyclic table embeds in a fourfold table. The ordinary
wrapped inputs never activate the extra write instruction. The
extra instruction will provide a family of direct alarm obstructions
on other inputs to that same compiled table.
-/
namespace Rule30.Transit.Bracket.Four
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (Target)
open Pulse (Word)
open Queue.Filter (Mark)
open CTS (Config next initial)

def pack : Word → Word
  | [] => []
  | b::w => false::false::b::false::pack w

theorem length (w : Word) : (pack w).length=w.length*4 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [pack,List.length_cons,ih];omega

theorem join (u v : Word) : pack (u++v)=pack u++pack v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [pack,List.cons_append,ih]

def parent (p : Target) (i : Fin (p.prog.size*4)) : Fin p.prog.size :=
  ⟨i.val/4,(Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩

def write (p : Target) (i : Fin (p.prog.size*4)) : Word :=
  if i.val%4=0 then [true]
  else if i.val%4=2 then pack (p.prog.rules (parent p i)) else []

def expand (p : Target) : Target where
  prog := ⟨p.prog.size*4,Nat.mul_pos p.prog.positive (by decide),write p⟩
  mark := ⟨p.mark.val*4+2,by have := p.mark.isLt;omega⟩
  width := p.width*4
  expands := by have := p.expands;omega
  fits := by
    intro i
    change (write p i).length≤p.width*4
    rw [write]
    split
    · have := p.expands;rw [List.length_cons,List.length_nil];omega
    split
    · rw [length];exact Nat.mul_le_mul_right 4 (p.fits _)
    exact Nat.zero_le _

def slot (p : Target) (q : Fin p.prog.size) (i : Fin 4) : Fin (expand p).prog.size :=
  ⟨q.val*4+i.val,by
    change q.val*4+i.val<p.prog.size*4
    have := i.isLt;have := q.isLt;omega⟩

def place (p : Target) (q : Fin p.prog.size) (i : Fin 4) (w : Word) :
    Config (expand p).prog := ⟨slot p q i,w⟩

def embed (p : Target) (c : Config p.prog) := place p c.phase 0 (pack c.tape)

theorem atSlot (p : Target) (q : Fin p.prog.size) (i : Fin 4) (w : Word) :
    (expand p).marked (place p q i w) ↔ i.val=2 ∧ q=p.mark ∧ w.head?=some true := by
  have e : slot p q i=(expand p).mark ↔ i.val=2 ∧ q=p.mark := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change q.val*4+i.val=p.mark.val*4+2 ↔ i.val=2 ∧ q.val=p.mark.val
    have := i.isLt;omega
  change (slot p q i=(expand p).mark ∧ w.head?=some true) ↔ _
  rw [e,and_assoc]

theorem lines (p : Target) (q : Fin p.prog.size) :
    (expand p).prog.rules (slot p q 2)=pack (p.prog.rules q) := by
  change write p (slot p q 2)=_
  have v : (slot p q 2).val=q.val*4+2 := rfl
  have h : parent p (slot p q 2)=q := by
    apply Fin.ext
    change (slot p q 2).val/4=q.val
    rw [v];omega
  rw [write,v,if_neg (by omega),if_pos (by omega),h]

theorem slots (p : Target) (q : Fin p.prog.size) :
    (expand p).inc (slot p q 0)=slot p q 1 ∧
    (expand p).inc (slot p q 1)=slot p q 2 ∧
    (expand p).inc (slot p q 2)=slot p q 3 ∧
    (expand p).inc (slot p q 3)=slot p (p.inc q) 0 := by
  have h := q.isLt
  refine ⟨?_,?_,?_,?_⟩ <;> apply Fin.ext <;>
    simp only [Target.inc,slot,show (expand p).prog.size=p.prog.size*4 from rfl,
      show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,
      show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl]
  · rw [Nat.mod_eq_of_lt (by omega)];omega
  · rw [Nat.mod_eq_of_lt (by omega)];omega
  · rw [Nat.mod_eq_of_lt (by omega)];omega
  by_cases e : q.val+1=p.prog.size
  · rw [show q.val*4+3+1=p.prog.size*4 by omega,e,Nat.mod_self,Nat.mod_self];omega
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem consume (p : Target) (q : Fin p.prog.size) (b : Bool) (w : Word) :
    next (⟨q,b::w⟩ : Config p.prog)=⟨p.inc q,w++p.emit q b⟩ := by
  cases b <;> simp [next,Target.inc,Target.emit]

theorem steps (p : Target) (q : Fin p.prog.size) (b : Bool) (w : Word) :
    let c : Config p.prog := ⟨q,b::w⟩
    let x := embed p c
    next x=place p q 1 (false::b::false::pack w) ∧
    next (next x)=place p q 2 (b::false::pack w) ∧
    next (next (next x))=place p q 3 (false::(pack w++pack (p.emit q b))) ∧
    next (next (next (next x)))=embed p (next c) := by
  obtain ⟨a,d,e,f⟩ := slots p q
  have g : (expand p).emit (slot p q 2) b=pack (p.emit q b) := by
    cases b
    · rfl
    exact lines p q
  simp only [embed,place,pack,consume (expand p),consume p,a,d,e,f,g,
    show ∀ (r : Fin (expand p).prog.size), (expand p).emit r false=[] from fun _ => rfl,
    List.append_nil,List.cons_append,join,true_and]

end Rule30.Transit.Bracket.Four