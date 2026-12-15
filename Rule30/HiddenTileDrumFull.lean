import Rule30.HiddenTileDrumCover

/-! A continuous receiver. The only input assumptions concern
the initial row. A first failed test inevitably sends an alarm,
whatever happens to its east. -/
namespace Rule30.HiddenTile.Drum
open Center.Reverse renaming word → segment

def mismatch (x : Row) (j t : Nat) :=
  field t (↑j-1)=false ∧ run x t j≠field t j

variable {x : Row} {j t : Nat}

theorem failed : ¬pass x (fixed j) t ↔ mismatch x j t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact h ⟨by unfold fixed;omega,fun _ u => Classical.byContradiction fun v => no ⟨u,v⟩,
      fun w => (Int.lt_irrefl _ w).elim⟩
  rintro ⟨a,b⟩ h
  exact b (h.2.1 (Int.le_refl _) a)

theorem firstFailed (h : Before x (field 0) j) (m : mismatch x j t) :
    ∃ s, Until x (fixed j) s ∧ mismatch x j s := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ok : ∀ r<t, pass x (fixed j) r
    · exact ⟨t,⟨h,ok⟩,m⟩
    apply Classical.byContradiction
    intro no
    exact ok fun r l => Classical.byContradiction fun u => no (ih r l (failed.mp u))

theorem Before.margin {i : Int} (h : Before x (field 0) i) (t : Nat) :
    Before (run x t) (field t) (i-↑t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [run,←advance]
    exact ih.next ⟨by omega,by omega,by omega⟩

theorem mismatch.opens (m : mismatch x j t) (a : Until x (fixed j) t) :
    run x (t+1) (↑j-1)≠field (t+1) (↑j-1) := by
  have h : Before (run x t) (field t) j := a.cut
  rw [run,←advance,step,step,h _ (by omega),h _ (by omega),Int.sub_add_cancel,m.1]
  exact (show ∀ a b c : Bool,b≠c → localRule a false b≠localRule a false c by decide) _ _ _ m.2

theorem mismatch.heard (m : mismatch x j t) (a : Until x (fixed j) t)
    (l : 16≤j) (d : 9≤t) : Absorb.Report x j t 6 112 := by
  let p := (t+7*j)%91
  have g : field p (-1)=false := (congruent (t:=p) (by unfold p;omega)).trans m.1
  have b : run x t j=(!field p 0) := by
    rw [congruent (t:=p) (u:=t) (i:=0) (j:=j) (by unfold p;omega)]
    exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ m.2
  apply Absorb.absorbs (p:=p) (by unfold p;omega) g x j t l _ rfl (by rw [segment,segment,b];omega) (a.earlier (fun _ _ => by unfold fixed;omega))
  refine ⟨d,?_⟩
  intro s _ hs
  have c : Until x (fixed j) s := ⟨a.1,fun i hi => a.2 i (by omega)⟩
  exact ⟨c.cut,a.2 s⟩

theorem responds (h : Before x (field 0) (↑j+9)) (l : 16≤j) :
    alarm.eventually x ↔ ∃ t, mismatch x j t := by
  have h₀ : Before x (field 0) j := fun i v => h i (by omega)
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    apply never (a:=fixed j) h₀ (fun _ => by unfold fixed;omega) _ hit
    exact fun t => Classical.byContradiction fun f => no ⟨t,failed.mp f⟩
  rintro ⟨t,m⟩
  obtain ⟨s,a,z⟩ := firstFailed h₀ m
  obtain ⟨u,q,_⟩ := z.heard a l (by
    by_cases c : s<9
    · exact False.elim (z.2 (h.margin s _ (by omega)))
    omega)
  exact ⟨u,q.1⟩

theorem receives (h : Before x (field 0) (↑j+9)) (l : 16≤j) :
    alarm.eventually x ↔ ∃ t, run x t (↑j-1)≠field t (↑j-1) := by
  have h₀ : Before x (field 0) j := fun i v => h i (by omega)
  rw [responds h l]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨s,a,z⟩ := firstFailed h₀ m
    exact ⟨s+1,z.opens a⟩
  rintro ⟨t,v⟩
  apply Classical.byContradiction
  intro no
  have q : Until x (fixed j) t :=
    ⟨h₀,fun i _ => Classical.byContradiction fun f => no ⟨i,failed.mp f⟩⟩
  exact v (q.cut _ (by unfold fixed;omega))

theorem continuous (h : Before x (field 0) (↑j+9)) (l : 16≤j) :
    alarm.eventually x ↔ ∃ t u, Until x (fixed j) t ∧ mismatch x j t ∧ First x u ∧
      (u%91=0 ∨ u%91=71) ∧ t+7*j≤u+84 ∧ u≤t+7*j+22 := by
  constructor
  · intro hit
    obtain ⟨t,m⟩ := (responds h l).mp hit
    have h₀ : Before x (field 0) j := fun i v => h i (by omega)
    obtain ⟨s,a,z⟩ := firstFailed h₀ m
    obtain ⟨u,q,r,b,c⟩ := z.heard a l (by
      by_cases e : s<9
      · exact False.elim (z.2 (h.margin s _ (by omega)))
      omega)
    exact ⟨s,u,a,z,q,r,by omega,by omega⟩
  rintro ⟨_,u,_,_,q,_⟩
  exact ⟨u,q.1⟩

end Rule30.HiddenTile.Drum
