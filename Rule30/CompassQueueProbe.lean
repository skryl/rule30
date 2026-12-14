import Rule30.CompassQueueBoundary

/-!
Bounded Boolean checks for the physical observations. These checks
avoid any need to decide an unbounded existential at a trial time.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue

def someUpTo (n : Nat) (p : Nat → Bool) := (List.range (n+1)).any p

def someBit (p : Bool → Bool) := p false || p true

theorem anyBound (n : Nat) (p : Nat → Bool) :
    someUpTo n p=true ↔ ∃ t, t≤n ∧ p t=true := by
  simp [someUpTo,Nat.lt_succ_iff]

theorem anyBit (p : Bool → Bool) : someBit p=true ↔ ∃ b, p b=true := by
  simp [someBit]

namespace Panel
variable (q : Panel)

def firstAt (x : Row) (p : Row → Bool) (t : Nat) : Bool :=
  decide (0<t) && p (q.after x t) &&
    (List.range t).all fun u => decide (u=0) || !p (q.after x u)

theorem probe (x : Row) (p : Row → Bool) (t : Nat) :
    q.firstAt x p t=true ↔ q.First x p t := by
  simp only [firstAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true',First]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨u,v,fun i a b => (h i b).resolve_left (by omega)⟩
  rintro ⟨u,v,h⟩
  refine ⟨⟨u,v⟩,?_⟩
  intro i a
  by_cases z : i=0
  · exact .inl z
  exact .inr (h i (by omega) a)

def popAt (x : Row) (j : Nat) (b : Option Bool) (t : Nat) : Bool :=
  q.clear j x && x (q.tap j) && someUpTo t fun a =>
    q.firstAt x (q.clear j) a &&
      let y := q.after x a
      if y (q.tap (j+1)) then
        q.firstAt y (q.clear (j+1)) (t-a) &&
          decide (b=(if q.after y (t-a) (q.tap (j+2)) then none else some false))
      else decide (t=a ∧ b=some true)

theorem readPop (x : Row) (j : Nat) (b : Option Bool) (t : Nat) :
    q.popAt x j b t=true ↔ q.Pop x j b t := by
  simp only [popAt,Pop,touch,Bool.and_eq_true,anyBound,q.probe]
  constructor
  · rintro ⟨h,a,u,v,z⟩
    refine ⟨h,a,v,?_⟩
    split at z
    · rename_i e
      rw [if_pos e]
      simp only [Bool.and_eq_true,q.probe,decide_eq_true_eq] at z
      exact ⟨t-a,z.1,by omega,z.2⟩
    rename_i e
    rw [if_neg e]
    exact of_decide_eq_true z
  rintro ⟨h,a,v,z⟩
  split at z
  · rename_i e
    obtain ⟨c,g,rfl,k⟩ := z
    refine ⟨h,a,by omega,v,?_⟩
    rw [if_pos e,Nat.add_sub_cancel_left,Bool.and_eq_true,q.probe,decide_eq_true_eq]
    exact ⟨g,k⟩
  rename_i e
  refine ⟨h,a,Nat.le_of_eq z.1.symm,v,?_⟩
  rw [if_neg e]
  exact decide_eq_true z

end Panel
end Rule30.Rotor.Front.Pair.Compass.Queue
