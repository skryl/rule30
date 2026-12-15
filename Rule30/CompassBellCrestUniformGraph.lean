import Rule30.CompassBellCrestUniformMap

/-!
A table-only graph over four phase residues. The encoder can
compute every admission set before seeing any input tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Plan (Target)

def keys (p : Target) :=
  let l := List.finRange p.prog.size
  l.flatMap fun b => l.flatMap fun r => l.flatMap fun n => l.map fun j =>
    Key.mk (p:=p) b r n j

theorem key (p : Target) (z : Key p) : z∈keys p := by
  have m (i : p.Phase) : i∈List.finRange p.prog.size :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
  exact List.mem_flatMap.mpr ⟨z.q,m _,List.mem_flatMap.mpr ⟨z.stop,m _,
    List.mem_flatMap.mpr ⟨z.total,m _,List.mem_map.mpr ⟨z.rank,m _,rfl⟩⟩⟩⟩

private theorem uniform {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (e : ∀ x,(f x).length=n) : (l.flatMap f).length=l.length*n := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append,ih,e,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem keyCount (p : Target) : (keys p).length=p.prog.size^4 := by
  let l := List.finRange p.prog.size
  have e : l.length=p.prog.size := List.length_finRange
  rw [show p.prog.size^4=l.length*(l.length*(l.length*l.length)) by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,e]]
  apply uniform
  intro b
  apply uniform
  intro r
  apply uniform
  intro n
  exact List.length_map _

namespace Pattern
variable {p : Target} (a : Pattern p)

def gate (u : List (Key p)) (z : Key p) :=
  z.q==p.mark || (a.children z).any (fun t => u.contains t)

def layer : Nat → List (Key p)
  | 0 => (keys p).filter (fun z => z.q==p.mark)
  | d+1 =>
    let u := layer d
    (keys p).filter (a.gate u)

def route (d : Nat) (z : Key p) := (a.layer d).contains z

theorem initial (z : Key p) : a.route 0 z=true ↔ z.q=p.mark := by
  rw [route,List.contains_iff_mem,layer,List.mem_filter,and_iff_right (key p z),beq_iff_eq]

theorem next (d : Nat) (z : Key p) :
    a.route (d+1) z=true ↔ z.q=p.mark ∨ ∃ t∈a.children z,a.route d t=true := by
  rw [route,List.contains_iff_mem,layer,List.mem_filter,and_iff_right (key p z)]
  simp only [gate,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,route]

theorem grows (d : Nat) (z : Key p) (h : a.route d z=true) : a.route (d+1) z=true := by
  induction d generalizing z with
  | zero => exact (a.next ..).mpr (.inl ((a.initial z).mp h))
  | succ d ih =>
    rw [a.next] at h ⊢
    rcases h with h|⟨t,l,g⟩
    · exact .inl h
    exact .inr ⟨_,l,ih t g⟩

private theorem filtered {α : Type} (f g : α → Bool) (l : List α)
    (h : ∀ x, f x=true → g x=true) : (l.filter f).Sublist (l.filter g) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons b l ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases e : f b=true
    · rw [if_pos e,if_pos (h b e)]
      exact ih.cons₂ b
    rw [if_neg e]
    split
    · exact ih.cons b
    exact ih

theorem nested (d : Nat) : (a.layer d).Sublist (a.layer (d+1)) := by
  cases d with
  | zero =>
    rw [layer,layer]
    apply filtered
    intro z h
    simp [gate,h]
  | succ d =>
    rw [layer,layer]
    apply filtered
    intro z h
    rw [gate,Bool.or_eq_true,List.any_eq_true] at h ⊢
    rcases h with h|⟨t,l,g⟩
    · exact .inl h
    exact .inr ⟨_,l,a.grows _ t g⟩

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
