import Rule30.ForwardDuetRead

/-!
During an append only the rear pair makes decisions. The front
pair follows its own rays whenever the current transfer phase
enables it. At the end its location is ready for the next pull.
-/
namespace Rule30.ForwardDuet
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open Pulse (Word)
open ForwardTandem (Cursor Film Aligned Emit Add)

inductive Write (d : Nat) : Word → Row → Row → Row → Row → Prop
  | done {x y} : Write d [] x y x y
  | bit {b v x y t u w z r s i j k} :
      Ride d (some b) x y t u i → Visit d t w j → Visit d w z k →
      Write d v z u r s → Write d (b::v) x y r s

variable {p : Program} {L : Film} {a b c e : Cursor}
variable {x y z w z' w' : Row} {d t u n : Nat} {v : Word}

theorem Write.unique (f : Write d v x y z w) (g : Write d v x y z' w') :
    z=z' ∧ w=w' := by
  induction f generalizing z' w' with
  | done => cases g;exact ⟨rfl,rfl⟩
  | bit h i j _ ih =>
    cases g with
    | bit h' i' j' v' =>
      obtain ⟨rfl,rfl,_⟩ := h.unique h'
      obtain rfl := (i.unique i').1
      obtain rfl := (j.unique j').1
      exact ih v'

theorem Ready.write (h : Ready p L c y) (x : Row) (f : Emit L v c t e u) :
    ∃ z, Write (data p).length v y x z (frame x (budget (data p).length (u-t))) ∧
      Ready p L e z := by
  induction f generalizing x y with
  | done =>
    simp only [Nat.sub_self,budget,Nat.mul_zero,Ruler.origin]
    exact ⟨_,.done,h⟩
  | @bit b v c t c' u d e r s _ _ _ l j k a ih =>
    obtain ⟨_,q,o⟩ := h.pass x l
    obtain ⟨_,f,g⟩ := o.hop j
    obtain ⟨_,m,n⟩ := g.hop k
    obtain ⟨z,p',b'⟩ := ih n (frame x (budget (data p).length (u-t)))
    obtain ⟨_,h'⟩ := h.2
    obtain ⟨_,n'⟩ := n.2
    have j' := (l.forward h'.high.1).2.2.1
    have k' := (a.forward n'.high.1).2.2.1
    rw [show s-t=u-t+(s-u) by omega,times,Ruler.add]
    exact ⟨z,.bit q f m p',b'⟩

theorem Ready.coast (h : Ready p L a x) (g : Aligned p L b n)
    (i : a.time≤b.time) (j : b.ray≤a.ray) :
    Ready p L b (frame x (budget (data p).length (b.time-a.time))) := by
  obtain ⟨⟨k,e,rfl⟩,s,v⟩ := h
  refine ⟨⟨k,by omega,?_⟩,_,g⟩
  rw [ForwardDelay.along,Nat.zero_add]
  funext l
  simp only [ForwardDelay.view,scene v,Nat.add_sub_of_le i,Ruler.origin]

theorem Ready.append (h : Ready p L a x) (g : Ready p L c y) (f : Add L a c v b e)
    (u : Aligned p L b n) :
    ∃ z w, Write (data p).length v y x w z ∧ Ready p L b z ∧ Ready p L e w := by
  obtain ⟨_,f',g'⟩ := g.write x f.1
  obtain ⟨_,i⟩ := g.2
  obtain ⟨a,b,_⟩ := f.forward i.high.1
  exact ⟨_,_,f',h.coast u a b,g'⟩

end Rule30.ForwardDuet
