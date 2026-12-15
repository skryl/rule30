import Rule30.WatchHeadCanalPrimeCheck

/-! Soundness of the finite universal-suffix check. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
open Packet Plan.Packed

private theorem retained (z : Nat) (s a : List Nat) (h : z∈s ∨ z∈a) :
    z∈List.eraseDups.loop s a := by
  induction s generalizing a with
  | nil => simpa [List.eraseDups.loop] using h
  | cons i s ih =>
    rw [List.eraseDups.loop]
    split
    · rename_i p
      have m := List.mem_of_elem_eq_true p
      apply ih
      rcases h with e|e
      · rcases List.mem_cons.mp e with rfl|f
        · exact Or.inr m
        exact Or.inl f
      exact Or.inr e
    apply ih
    simp only [List.mem_cons] at h ⊢
    rcases h with (v|v)|v
    · exact Or.inr (Or.inl v)
    · exact Or.inl v
    exact Or.inr (Or.inr v)

private theorem bit (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {b : Int} {t k z : Nat} {s : List Nat}
  {accept : Nat → Nat → Bool}

theorem valid (h : Lower x b t) (u : Has x (b+1) 16 z) (e : z∈s)
    (v : verify accept k t s=true) :
    trace x b t k ∧ ∃r,Has (run x k) (b+1) 16 r ∧ accept (t+k) r=true := by
  induction k generalizing x t z s with
  | zero =>
    rw [verify,List.all_eq_true] at v
    exact ⟨⟨fun _ _ => by omega,h⟩,_,u,v z e⟩
  | succ k ih =>
    rw [verify,Bool.and_eq_true,List.all_eq_true] at v
    have d := v.1 _ e
    rw [Bool.or_eq_true,Bool.not_eq_true'] at d
    have off : ¬hit x b := by
      rintro ⟨g,p⟩
      have f := u 0 (by decide)
      simp only [Int.natCast_zero,Int.add_zero,p] at f
      rw [h.current] at g
      rw [f,g] at d
      simp at d
    let a := x (b+1+↑(16:Nat))
    let r := step16 t z a
    have l : r∈next t s := by
      apply retained
      apply Or.inl
      exact List.mem_flatMap_of_mem e (by unfold r;cases a <;> simp)
    have g : Has (Rule30.step x) (b+1) 16 r := by
      have w := bit x b
      rw [h.current] at w
      have q := (w.append (u.append (bit x _))).after (m:=16) 1 (by decide)
      intro i hi
      rw [show r=step16 t z a by rfl,step16,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
      exact q _ hi
    obtain ⟨⟨m,w⟩,j,p,f⟩ := ih (h.next off) g l v.2
    rw [show k+1=1+k by omega,run_add,←Nat.add_assoc]
    refine ⟨⟨?_,?_⟩,_,p,f⟩
    case refine_2 => rw [run_add,←Nat.add_assoc];exact w
    intro i hi
    cases i with
    | zero => exact ⟨h,off⟩
    | succ n =>
      rw [show n+1=1+n by omega,run_add,←Nat.add_assoc]
      exact m n (by omega)

theorem quiet (h : Lower x b t) (u : Has x (b+1) 16 z) (e : z∈s)
    (v : verify locked k t s=true) : Off x b := by
  obtain ⟨a,r,g,p⟩ := valid h u e v
  rw [locked,sleeps,decide_eq_true_eq] at p
  apply a.off
  apply Locked.forever (t:=t+k)
  refine ⟨a.2,r%2^11,p,?_⟩
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact g i (by omega)

theorem alarm (h : Lower x b t) (u : Has x (b+1) 16 z) (e : z∈s)
    (v : verify hot k t s=true) : First x b k := by
  obtain ⟨a,r,g,p⟩ := valid h u e v
  rw [hot,Bool.and_eq_true,Bool.not_eq_true'] at p
  have f := g 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  exact ⟨⟨a.2.current.trans p.1,f.symm.trans p.2⟩,fun i l => (a.1 i l).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
