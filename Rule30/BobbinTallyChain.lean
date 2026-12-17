import Rule30.BobbinTallyRelay

/-! Two successive banks of regenerated operands. A replacement of
just the first bank changes the second bank and the final output.
One can also replace only the second bank on that same trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false
set_option maxRecDepth 10000


theorem identity {u a : Word} {p : Index} (g : marked u p a) : patch u p a=u := by
  induction p generalizing a with
  | nil => cases a <;> first | rfl | contradiction
  | cons i p ih =>
    cases a with
    | nil => contradiction
    | cons x a =>
      have e : u.set i x=u := by
        apply List.ext_getElem?
        intro j
        by_cases z : i=j
        · subst j
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp g.1).choose,g.1]
        exact List.getElem?_set_ne z
      rw [patch,e,ih g.2]

def last (w : Tape) := (0:Digit)::0::w
def layout (c : Bool) (a : Word) (w : Tape) := front c a++(packets a.length++last w)
def entry (r : Nat) (c : Bool) (a : Word) (w : Tape) := layer (layout c a w) (3*r)
def page (r n : Nat) (u : Word) (w : Tape) := relay r n u++layer (last w) (3*r+1)
def readout (r n k : Nat) := 5*(bias r n+r+k)+3

variable {a b x u z : Word} {c : Bool} {j r n m : Nat} {w : Tape}

theorem entryReads (r : Nat) (c : Bool) (a : Word) (w : Tape) :
    marked (entry r c a w) (operands r a.length) a := by
  rw [entry,layout,layerAppend]
  exact wider (choices r c (a:=a) rfl).1 _

theorem advances (e : phase j=4) (l : b.length=a.length)
    (h : line source x j=patch (entry r c a w) (operands r a.length) b) :
    let k := j+(entry r c a w).length
    writes x j (operands r a.length) b ∧ phase k=4 ∧
      ∃u,pre u c r a.length (total b) ∧ line source x k=page r a.length u w := by
  have y := changed (ready _ _) (entryReads r c a w) l
  have f := writePage e h y (ready _ _)
  obtain ⟨p,q,s⟩ := choices r c l
  obtain ⟨v,t,d⟩ := push r c l
  have z : patch (entry r c a w) (operands r a.length) b=
      input r c a b++layer (packets a.length++last w) (3*r) := by
    rw [entry,layout,layerAppend,before p,q]
  have g := advance e (h.trans z) (Weft.joined t (transfer _ _))
  have len := congrArg List.length z
  rw [same] at len
  rw [←len,layerAppend,←List.append_assoc] at g
  exact ⟨f,g.1,v,d,g.2⟩

theorem middleReads (g : pre u c r n m) (h : m≤n) (l : span n≤r) (w : Tape) :
    marked (page r n u w) (pins r n) (answer n m c) := wider (selected g h l) _

theorem endHead (q : u.length=5*(bias r n+m)) (l : m≤r) {k : Nat} (t : k≤r) (w : Tape) :
    (u++layer (last w) (3*r+2))[readout r n k]?=some (decide (m=k)) := by
  rw [last,layerCons,layerCons,(middle r).2,center,List.append_assoc (copies Y r) (Z++guard)
    (layer w (3*r+2))]
  exact locate q l t _

theorem finish (e : phase j=4) (g : pre u c r n m) (h : m≤n) (l : span n≤r)
    (p : z.length=span n) (q : line source x j=patch (page r n u w) (pins r n) z) :
    let k := j+(page r n u w).length
    writes x j (pins r n) z ∧ phase k=4 ∧
      ∀i≤r,Write x (k+readout r n i) 2 (decide (total z=i)) := by
  obtain ⟨y,t,v⟩ := result g h l p
  have v1 := selected g h l
  have v2 := writePage e q (changed (pinsClean l) (middleReads g h l _) (p.trans (names _ _ _).symm))
    (pinsClean l)
  rw [page,before v1] at q
  have a := advance e q (Weft.joined t (transfer _ _))
  rw [List.length_append,same,←List.length_append] at a
  refine ⟨v2,a.1,?_⟩
  intro i m
  exact Gate.readAt a.1 a.2 (endHead v (Nat.le_trans (bound _) (Nat.le_trans (Nat.le_of_eq p) l)) m w)


end Rule30.ForwardLoom.Bobbin.Trit.Tally
