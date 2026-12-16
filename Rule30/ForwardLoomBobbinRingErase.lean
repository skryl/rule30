import Rule30.ForwardLoomBobbinRingDelivery

/-! Deleting just a phase-three high deletes just one emitted zero.
All later writers in this same generation keep their original
symbol and shift their whole appendant one place earlier. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line table tick)

variable {x w : Word} {s t m j k : Nat}

theorem remove {v p u : Word} (a : line source x j=true::(p++true::(v++u)))
    (b : phase j=3) (d : j+1+p.length=k) (c : Route x k t m)
    (f : k+1+v.length=t) :
    ∃u,line source x j=true::u ∧
      ∀y,line source y j=false::u → ∃m',m=m'+1 ∧ Route y k t m' := by
  refine ⟨_,a,?_⟩
  intro y e
  have g : line source x (j+1)=p++(true::((v++u)++[false])) := by
    rw [tick,a,show table source j=birth (phase j) from rfl,b]
    change (p++true::(v++u))++[false]=_
    rw [List.append_assoc,List.cons_append]
  have g' : line source y (j+1)=p++true::(v++u) := by
    rw [tick,e];rfl
  have hx := sweep g
  have hy := sweep g'
  rw [d,List.cons_append] at hx hy
  obtain ⟨v',u',z,hr,_,ht,_,hm⟩ := c
  have a1 := congrArg List.length (hr.symm.trans hx)
  simp only [List.length_cons,List.length_append,List.length_nil] at a1
  rw [List.append_assoc] at hy
  refine ⟨_,?_,launch hy f.symm rfl⟩
  rw [List.length_append]
  omega

theorem editBefore (h : line source x s=w)
    (a : w[j]?=some true) (b : phase (s+j)=3) (u : j<k)
    (e : w[k]?=some true) (c : Route x (s+k) (s+w.length) m) :
    ∃v,line source x (s+j)=true::v ∧
      ∀y,line source y (s+j)=false::v → ∃m',m=m'+1 ∧ Route y (s+k) (s+w.length) m' := by
  obtain ⟨p,f,g⟩ := mark a
  have d := sweep (h.trans p)
  rw [f,List.cons_append] at d
  have a' : (w.drop (j+1))[k-(j+1)]?=some true := by
    rw [List.getElem?_drop,Nat.add_sub_of_le (by omega),e]
  obtain ⟨p',f',g'⟩ := mark a'
  rw [p',List.append_assoc,List.cons_append] at d
  exact remove d b (by omega) c (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
