import Rule30.CompassRingWrite

/-!
After the end search, the next marks finish at the aligned phase
for the recoded final symbol and the appendant. The first band
match restores the exact prefix, including at the boundary when
its positive residue equals a full period.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

theorem straight (j n m : Nat) (a : n≤m) :
    ∃ e, q.Marks (4*j) (m-n) (live (scale j*n)) e ∧ scale j*n+e=scale j*m := by
  exact ⟨scale j*(m-n),(marks (Nat.dvd_mul_right ..) _ _).mpr rfl,by
    rw [←Nat.mul_add,Nat.add_sub_of_le a]⟩

theorem loaded (j : Nat) {v : Word} (h : v≠[]) :
    ∃ t, Write (row j []) (table v) t ∧ launch j []+t=launch j v := by
  have a := large h
  obtain ⟨e,u,r⟩ := straight j 13 (body v+1) (by omega)
  rw [show body v+1-13=body v-12 by omega] at u
  rw [table,if_neg h]
  exact ⟨e,.fresh (empty ..) (touch ..) u,r⟩

set_option maxRecDepth 4096 in
theorem recoded (j : Nat) (u : Word) (b : Bool) {v : Word} (h : v≠[]) :
    ∃ t, Write (row j (u++[b])) (table v) t ∧
      launch j (u++[b])+t=launch j (u++b::v) := by
  let k := j+u.length
  obtain ⟨a,g,z⟩ := search j u b
  obtain ⟨e,r,m⟩ := straight k 208 _ (grows b h)
  obtain ⟨d,l,p,s⟩ := split j u b
  have f : q.after (row j (u++[b])) a=live (scale k*208) := by
    rw [row,advance,z]
  rw [table,if_neg h]
  refine ⟨a+e+d,.last g ?_ ?_,?_⟩
  · rw [f];exact r
  · rw [f,advance,m,row,s []]
    exact firstReturn _ (Nat.dvd_mul_right ..) (Nat.lt_of_lt_of_le (positive _) l) p
  rw [←Nat.add_assoc,←Nat.add_assoc,z,m,s v]

theorem append (j : Nat) (w v : Word) :
    ∃ t, Write (row j w) (table v) t ∧ launch j w+t=launch j (w++v) := by
  by_cases h : v=[]
  · rw [h,table,if_pos rfl,List.append_nil]
    exact ⟨0,.idle,rfl⟩
  by_cases z : w=[]
  · rw [z,List.nil_append]
    exact loaded _ h
  obtain ⟨u,b,rfl⟩ := final w z
  rw [List.append_assoc,List.cons_append,List.nil_append]
  exact recoded j u b h

theorem written {j t : Nat} {w v : Word} (h : Write (row j w) (table v) t) :
    q.after (row j w) t=row j (w++v) := by
  obtain ⟨u,g,a⟩ := append j w v
  rw [writeUnique h g,row,advance,a,row]

end Rule30.Rotor.Front.Pair.Compass.Ring
