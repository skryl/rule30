import Rule30.PentaShadeCalendar

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

/-- Any suffix is allowed. It is independent of the tag table. -/
def pad {n : Nat} (f : Fin n → Bool) : Word := List.ofFn f

def branch (p : CTS.Program) (q : Panel) (w : Word) {n : Nat}
    (f : Fin n → Bool) (i : Fin n) := select p q w (pad f) (w.length+i.val)

def voltage (p : CTS.Program) (w : Word) (j : Nat) :=
  (line p w j).head?.getD false

theorem expose (q : Panel) (f : Fin n → Bool) (i : Fin n)
    (h : line p w (w.length+i.val)≠[]) :
    branch p q w f i=(f i ^^ voltage p w (w.length+i.val)) := by
  have u := bit q (pad f) h
  have e := extra q w (pad f) (show i.val<(pad f).length by simp [pad])
  rw [start,literal] at e
  rw [e] at u
  simp only [pad,List.getElem_ofFn,Fin.eta] at u
  change (f i ^^ branch p q w f i)=voltage p w (w.length+i.val) at u
  rw [←u,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

/-- The action on choices is an involution for every live block
of generated symbols. This statement does not supply the choices
to the reader. They are still determined by its observations. -/
theorem involution (q : Panel) (h : ∀i:Fin n,line p w (w.length+i.val)≠[])
    (f : Fin n → Bool) : branch p q w (branch p q w f)=f := by
  funext i
  rw [expose q _ _ (h i),expose q _ _ (h i),Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem uniquePad (q : Panel) (h : ∀i:Fin n,line p w (w.length+i.val)≠[])
    (f g : Fin n → Bool) : branch p q w f=g ↔ f=branch p q w g := by
  constructor
  · intro a
    rw [←a,involution q h]
  intro a
  rw [a,involution q h]

theorem scramble (q : Panel) (h : ∀i:Fin n,line p w (w.length+i.val)≠[])
    (g : Fin n → Bool) : ∀i:Fin n,
    let z := pad (branch p q w g)
    select p q w z (w.length+i.val)=g i ∧
      ∀a,sample q (row q w z) a (w.length+i.val) (g i)=voltage p w (w.length+i.val) := by
  intro i z
  have e : select p q w z (w.length+i.val)=g i := congrFun (involution q h g) i
  refine ⟨e,fun a => ?_⟩
  rw [←e,reads q z a (h i)]
  rfl

end Rule30.Penta.Shade
