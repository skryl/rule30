import Rule30.BobbinLogicReturnAnchorGraph

/-! A finite index for all arcs at a fixed number of sweeps.
Each index specifies at most one arc, including the entire label. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
open Action (act below)
open Drift (Sends)
set_option Elab.async false

variable {a b c d s t u v w x y z : Tape} {h : Nat}

theorem size (s w : Tape) : (below w s).length ≤ 2^s.length*w.length := by
  induction s generalizing w with
  | nil => simp [below]
  | cons i s ih =>
    rw [below,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    have e : (send i w).ones.length ≤ 2*w.length :=
      Nat.le_trans (Nat.le_of_eq (Energy.mass.length w i)) (Energy.mass.bound w)
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ e)

structure Key (h : Nat) where
  cursor : Fin h → Digit
  letter : Digit
  offset : Fin (2^h)

def Key.labels (k : Key h) (s w t : Tape) :=
  ∃a b l r y,a.length=k.offset.val ∧
    Sends (List.ofFn k.cursor) [k.letter] y (a++k.letter::b) ∧
    West (List.ofFn k.cursor) a.reverse s l ∧ East y b t r ∧ w=l++k.letter::r

theorem Key.unique {k : Key h} (e : k.labels s w t) (g : k.labels x v y) :
    s=x ∧ w=v ∧ t=y := by
  obtain ⟨a,b,l,r,p,i,j,m,n,rfl⟩ := e
  obtain ⟨a',b',l',r',p',i',j',m',n',rfl⟩ := g
  obtain rfl := j.1.symm.trans j'.1
  obtain ⟨rfl,c⟩ := List.append_inj (j.2.symm.trans j'.2) (i.trans i'.symm)
  obtain rfl := (List.cons.inj c).2
  obtain ⟨rfl,rfl⟩ := m.unique m'
  obtain ⟨rfl,rfl⟩ := n.unique n'
  exact ⟨rfl,rfl,rfl⟩

theorem finite (l : s.length=h) : Arc s w t ↔ ∃k : Key h,k.labels s w t := by
  constructor
  · rintro ⟨i,a,b,left,right,x,y,k,m,n,e⟩
    obtain ⟨_,g,_⟩ := m.sound
    have f : h=x.length := by rw [←g.1,Action.length,l]
    rw [f]
    have j : a.length<2^x.length := by
      have a' := size x [i]
      rw [k.2,List.length_append,List.length_cons,List.length_singleton,Nat.mul_one] at a'
      omega
    have eq : List.ofFn x.get=x := by
      apply List.ext_getElem (by simp)
      intros
      simp
    refine ⟨⟨x.get,i,⟨_,j⟩⟩,a,b,left,right,y,rfl,?_,?_,n,e⟩
    · simpa only [eq] using k
    · simpa only [eq] using m
  rintro ⟨k,a,b,left,right,y,_,g,m,n,e⟩
  exact ⟨k.letter,a,b,left,right,List.ofFn k.cursor,y,g,m,n,e⟩

/-- An incoming surplus is consumed by a deterministic queue before
any further choices of arcs. -/
theorem incoming :
    (∃v,Sends s w t v ∧ a++v=w) ↔
      ∃u x y,w=x++y ∧ East s a u x ∧ Path u y t := by
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨u,x,y,d,g,f⟩ := East.extract h e
    exact ⟨u,x,y,d,g,decompose f⟩
  rintro ⟨u,x,y,rfl,g,f⟩
  obtain ⟨v,h,e⟩ := g.sound
  exact ⟨v++y,h.join f.sound,by rw [←List.append_assoc,e]⟩

/-- Moving the surplus to the opposite edge uses the inverse queue. -/
theorem outgoing :
    (∃v,Sends s w t v ∧ v++a=w) ↔
      ∃u x y,w=x++y ∧ Path s x u ∧ West t a.reverse u y := by
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨u,x,y,d,g,f⟩ := West.extract h (a:=a.reverse) (by rwa [List.reverse_reverse])
    exact ⟨u,x,y,d,decompose g,f⟩
  rintro ⟨u,x,y,rfl,g,f⟩
  obtain ⟨v,h,e⟩ := f.sound
  rw [List.reverse_reverse] at e
  exact ⟨x++v,g.sound.join h,by rw [List.append_assoc,e]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
