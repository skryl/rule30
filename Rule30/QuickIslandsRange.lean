import Rule30.QuickIslandsSingle

/-! Repeated failed tests after real writes, followed by a
generated success. A separate tape is productive forever. -/
namespace Rule30.Quick.Islands.Tag

/-- (10001100)^n 1100. -/
def trial (n : Nat) : Tape := List.ofFn fun j : Fin (8*n+4) =>
  decide (j.val%4=0 ∨ j.val%8=5 ∨ j.val=8*n+1)

theorem size (n : Nat) : (trial n).length=8*n+4 := List.length_ofFn

theorem symbol (n i : Nat) (a : i<(trial n).length) :
    bit (trial n) i=true ↔ i%4=0 ∨ i%8=5 ∨ i=8*n+1 := by
  rw [bit,List.getElem?_eq_getElem a]
  simp only [trial,List.getElem_ofFn,Option.getD_some,decide_eq_true_eq]

theorem written2 (n i : Nat) (a : i<(trial n).length) (p : i%4=0) :
    output (trial n) i=[false,false] := by
  rw [output,original a,if_pos ((symbol _ _ a).mpr (.inl p)),p];rfl

theorem written4 (n i : Nat) (a : i<(trial n).length)
    (p : i%8=5 ∨ i=8*n+1) : output (trial n) i=[true,false,false,false] :=
  (send _ _).mpr ⟨by omega,(original a).trans ((symbol _ _ a).mpr (.inr p))⟩

theorem residue (n j : Nat) (a : j≤(trial n).length) :
    total (trial n) j%4=if 1≤j%8 ∧ j%8≤4 then 2 else 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g := ih (by omega)
    have l : j<(trial n).length := a
    rw [count]
    by_cases e : j%4=0
    · rw [written2 _ _ l e]
      simp only [List.length_cons,List.length_nil]
      split at g <;> split <;> omega
    have m : (output (trial n) j).length=0 ∨ (output (trial n) j).length=4 := by
      unfold output rule
      rw [if_neg e]
      split
      · split <;> decide
      decide
    split at g <;> split <;> omega

theorem condition (n i : Nat) : Later (trial n) i ↔ i=8*n+1 := by
  constructor
  · rintro ⟨a,b,c,d⟩
    have g := residue _ _ (Nat.le_of_lt a)
    rw [size] at d
    rw [symbol _ _ a] at c
    split at g <;> omega
  rintro rfl
  have l : 8*n+1<(trial n).length := by rw [size];omega
  have g := residue _ _ (Nat.le_of_lt l)
  refine ⟨l,by omega,(symbol _ _ l).mpr (.inr (.inr rfl)),?_⟩
  rw [size]
  split at g <;> omega

theorem misses (n k : Nat) (l : k<n) :
    let w := trial n
    let i := 8*k+5
    let y := run (board (load w)) (240*slot (secondSlot w i))
    output w (8*k)=[false,false] ∧ output w (8*k+4)=[false,false] ∧
    output w i=[true,false,false,false] ∧ y 7=false ∧ y 9=false ∧
    ¬watch.fires (run y 77) := by
  dsimp only
  have a : 8*k+5<(trial n).length := by rw [size];omega
  have b := compare (by rw [size];omega : (trial n).length%2=0) a (by omega)
  have h := residue _ _ (Nat.le_of_lt a)
  have c : ¬((trial n).length+total (trial n) (8*k+5))%4=2 := by
    rw [size]
    split at h <;> omega
  have u := mt b.1.mp c
  have p := Bool.eq_false_iff.mpr u
  exact ⟨written2 _ _ (by omega) (by omega),written2 _ _ (by omega) (by omega),
    written4 _ _ a (.inl (by omega)),p,b.2.1.trans p,
    fun e => by have := (condition _ _).mp (b.2.2.mp e);omega⟩

theorem only (d : Layout) (n t : Nat) :
    watch.fires (run (d.install (trial n)) t) ↔
      t=d.when (secondSlot (trial n) (8*n+1)) := by
  have a (i : Nat) : ¬Direct (trial n) i := by
    rintro ⟨l,e,h⟩
    rw [symbol _ _ l] at h
    omega
  rw [d.scans]
  simp [a,condition]

theorem live : ∀ j,¬CTS.halted (config [false,true,false,false,false] j) := by
  let w : Tape := [false,true,false,false,false]
  have a (k : Nat) : config w (1+4*k)=config w 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 1+4*(k+1)=1+4*k+1+1+1+1 by omega,more,more,more,more,ih]
      simp [config,w,iterateSource,CTS.initial,CTS.next,machine,rule]
      decide +kernel
  intro j
  change (config w j).tape≠[]
  by_cases e : j=0
  · rw [e];intro g;contradiction
  let k := (j-1)/4
  rcases (show j=1+4*k ∨ j=1+4*k+1 ∨ j=1+4*k+1+1 ∨ j=1+4*k+1+1+1 by
    unfold k;omega) with b|b|b|b
  all_goals
    rw [b]
    repeat' rw [more]
    rw [a]
    intro h
    contradiction

theorem ongoing (d : Layout) :
    (∀ j,¬CTS.halted (config [false,true,false,false,false] j)) ∧
    ¬watch.eventually (d.install [false,true,false,false,false]) := by
  refine ⟨live,?_⟩
  rintro ⟨t,h⟩
  rcases (d.scans _ _).mp h with ⟨i,⟨a,b,c⟩,_⟩|⟨i,u,_⟩
  · change i<5 at a
    rw [show i=2 by omega] at c
    contradiction
  exact (by decide : ¬[false,true,false,false,false].length%2=0) u.data.1

end Rule30.Quick.Islands.Tag
