import Rule30.BobbinLogicReturnBroadcastWrite

/-! The next bit is written at the least remaining deadline,
irrespective of the spatial order of the timer words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
set_option Elab.async false

def ordered (xs : List Event) := xs.Pairwise (fun a b => a.date<b.date)
def endEvent (e : Event) (xs : List Event) := (e::xs).getLast (by simp)

variable {x k : Nat} {xs ys : List Event} {e : Event} {u : Tape}

theorem sortedEarlier (o : ordered xs) (p : pending k xs) :
    ordered (xs.map (earlier k)) := by
  rw [ordered,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ o
  intro a b h _ l
  have := p a h
  change a.date-k<b.date-k
  omega

theorem first (o : ordered (e::ys)) (a : xs.Perm (e::ys)) :
    pending e.date xs := by
  intro i h
  rcases List.mem_cons.mp (a.mem_iff.mp h) with rfl|m
  · exact Nat.le_refl _
  exact Nat.le_of_lt ((List.pairwise_cons.mp o).1 i m)

theorem finish (g : ready 0 x [e] u) :
    Released (write x e) e.code (turns ⟨4,u⟩ (29*(e.date+1))) := by
  obtain ⟨v,r,h⟩ := advance g (d:=e.date) (by intro a m;simp at m;subst a;exact Nat.le_refl _)
  rw [Nat.mul_succ,turns.add,r]
  exact last (e:=earlier e.date e) h (Nat.sub_self _)

theorem again (o : ordered (e::ys)) (a : xs.Perm (e::ys)) (g : ready (k+1) x xs u) :
    ∃zs v,zs.Perm (ys.map (earlier (e.date+1))) ∧
      turns ⟨4,u⟩ (29*(e.date+1))=⟨4,v⟩ ∧ ready k (write x e) zs v := by
  obtain ⟨l,r,b⟩ := List.append_of_mem (a.mem_iff.mpr (List.mem_cons_self ..))
  subst xs
  have c : (l++r).Perm ys := (List.perm_middle.symm.trans a).cons_inv
  obtain ⟨w,t,h⟩ := advance g (first o a)
  rw [List.map_append,List.map_cons] at h
  have m : pending 1 (l.map (earlier e.date)++r.map (earlier e.date)) := by
    rw [←List.map_append]
    intro i y
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp y
    have d : e.date<j.date := (List.pairwise_cons.mp o).1 j (c.mem_iff.mp jm)
    change 1≤j.date-e.date
    omega
  obtain ⟨v,wv,y⟩ := writeOne h m (Nat.sub_self _)
  rw [←List.map_append,List.map_map] at y
  simp only [Function.comp_def,shift] at y
  rw [Nat.mul_succ,turns.add,t]
  exact ⟨_,v,c.map _,wv,y⟩

theorem endShift (k : Nat) (e : Event) (xs : List Event) :
    endEvent (earlier k e) (xs.map (earlier k))=earlier k (endEvent e xs) := by
  exact List.getLast_map (l:=e::xs) (f:=earlier k) (by simp)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
