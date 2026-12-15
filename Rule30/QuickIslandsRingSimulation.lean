import Rule30.QuickIslandsRingLayout

/-! Full-row simulation at every command, including commands
after any earlier reports. The observer is a fixed five-site
predicate on each individual physical row. -/
namespace Rule30.Quick.Islands.Ring.Tag

def view (w : Tape) (j : Nat) := run (start w) (clock w j)

theorem immediate (w : Tape) (j : Nat) :
    watch.fires (view w j) ↔ target.marked (source w j) := by
  rw [view,exact]
  constructor
  · rintro ⟨i,h,e⟩
    rwa [same_clock e]
  exact fun h => ⟨j,h,rfl⟩

def sim : Simulation (@CTS.next machine) target.marked watch where
  Rel s x := ∃ w j,s=source w j ∧ x=view w j
  finish := by
    rintro _ _ ⟨w,j,rfl,rfl⟩ m
    exact ⟨0,(immediate _ _).mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,rfl,rfl⟩ m
    have a := forward w j (j+1) (by omega)
    refine ⟨clock w (j+1)-clock w j,by omega,⟨w,j+1,(more w j).symm,?_⟩,?_⟩
    · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l h
    rw [view,←run_add,exact] at h
    obtain ⟨i,f,e⟩ := h
    rcases Nat.lt_trichotomy i j with u|u|u
    · have := forward w i j u;omega
    · exact m (u ▸ f)
    by_cases b : i=j+1
    · rw [b] at e;omega
    have := forward w (j+1) i (by omega)
    omega

theorem initial (w : Tape) :
    sim.Rel (CTS.initial machine w) (code.row w) := by
  rw [encoded]
  exact ⟨w,0,rfl,rfl⟩

theorem certificate (w : Tape) :
    watch.eventually (code.row w) ↔ Halts CTS.next target.marked (CTS.initial machine w) :=
  (sim.correct (initial w)).symm

private def dead : Row := fun _ => false

private theorem tip (w : Tape) : Rightmost (start w) dead 10 := by
  constructor
  · have a := eastern w 9
    change start w 10=true at a
    rw [a];decide
  intro i hi
  obtain ⟨j,rfl,h⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := ⟨(i-1).toNat,by omega,by omega⟩
  rw [eastern]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
    (Nat.pow_le_pow_right (by decide) h))

private theorem end_at (w : Tape) (t : Nat) :
    Rightmost (run (start w) t) dead (10+↑t) := by
  have a : run dead t=dead := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  have b := (tip w).after t
  rwa [a] at b

theorem distinct (w v : Tape) (m n : Nat)
    (h : run (start w) m=run (start v) n) : w=v ∧ m=n := by
  have a := end_at w m
  rw [h] at a
  have := a.unique (end_at v n)
  have g : m=n := by omega
  subst n
  refine ⟨unique ?_,rfl⟩
  by_cases b : start w=start v
  · exact b
  exact False.elim (run_ne_of_bounded (r:=10) b
    (fun i l => ((tip w).2 i l).trans ((tip v).2 i l).symm) m h)

theorem functional {x : Row} {s r : Cfg} (a : sim.Rel s x) (b : sim.Rel r x) : s=r := by
  obtain ⟨w,i,rfl,e⟩ := a
  obtain ⟨v,j,rfl,q⟩ := b
  obtain ⟨rfl,h⟩ := distinct _ _ _ _ (e.symm.trans q)
  rw [same_clock h]

end Rule30.Quick.Islands.Ring.Tag
