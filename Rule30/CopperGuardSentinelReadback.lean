import Rule30.CopperGuardSentinelDepth

/-!
At every first disagreement, the echo compiler puts the last
distinguishing ray at exactly rank 32+48 times the common prefix
length. The two suffixes may differ arbitrarily.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age)

def stage (w : Word) (b : Bool) (v : Word) := (w++[b])++v

theorem cutoff (w : Word) (b : Bool) : rank w<depth echo (w++[b]) := by
  rw [rank,depth,GuardFork.cost,length,List.length_append,List.length_singleton,
    show GuardFork.span (program echo)=24 from rfl]
  omega

theorem initialSegment (w v : Word) (b : Bool) (i : Int) (h : cut w≤i) :
    strip echo (stage w b v) 0 i=(base echo).row
      ((socket echo (stage w b v)).bias+age 0 (input echo (w++[b]))) i := by
  have a := (base echo).decreasing (cutoff w b)
  have d : (base echo).tap (depth echo (w++[b])+1)<i :=
    Int.lt_trans ((base echo).decreasing (Nat.lt_succ_self _)) (Int.lt_of_lt_of_le a h)
  rw [stage,upper echo (w++[b]) v i (Int.le_trans (Int.le_of_lt a) h),GuardFork.Socket.entry]
  let j := depth echo (w++[b])+1
  have e := commonAge echo (w++[b]) v []
  rw [List.append_nil] at e
  have g (r : Nat) :
      (r+age 0 (input echo (w++[b]++v)))%2^j=(r+age 0 (input echo (w++[b])))%2^j := by
    unfold j
    rw [←Nat.add_mod_mod,←Nat.add_mod_mod r (age 0 (input echo (w++[b]))),e]
  by_cases s : i≤(base echo).d
  · exact ((base echo).band _ _ _).mp (((base echo).residue _ _ _).mpr (g _)) i d s
  rw [(base echo).fixed _ _ (by omega),(base echo).fixed _ _ (by omega)]

theorem sharp (w u v : Word) (e : u.length=v.length) :
    Rightmost (strip echo (stage w true u) 0) (strip echo (stage w false v) 0) (cut w) := by
  let a := (socket echo (stage w false v)).bias
  have h : (socket echo (stage w true u)).bias=a := by
    change GuardBank.adjust (base echo) ((socket echo (stage w true u)).command+1)=
      GuardBank.adjust (base echo) ((socket echo (stage w false v)).command+1)
    rw [equalCommand echo (stage w true u) (stage w false v) (by simp [stage,e])]
  have g : Rightmost ((base echo).row (a+age 0 (input echo (w++[true]))))
      ((base echo).row (a+age 0 (input echo (w++[false])))) (cut w) := by
    rw [gapAge,←Nat.add_assoc]
    exact (base echo).front _ _
  constructor
  · rw [initialSegment _ _ _ _ (Int.le_refl _),initialSegment _ _ _ _ (Int.le_refl _),h]
    exact g.1
  intro i l
  rw [initialSegment _ _ _ _ (Int.le_of_lt l),initialSegment _ _ _ _ (Int.le_of_lt l),h]
  exact g.2 i l

theorem distinct (x y : Word) (e : x.length=y.length) (d : x≠y) :
    ∃ w u v : Word, u.length=v.length ∧
      ((x=stage w true u ∧ y=stage w false v) ∨ (y=stage w true u ∧ x=stage w false v)) := by
  induction x generalizing y with
  | nil => exact False.elim (d (List.length_eq_zero_iff.mp e.symm).symm)
  | cons b x ih =>
    cases y with
    | nil => simp at e
    | cons c y =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      by_cases a : b=c
      · subst c
        obtain ⟨w,u,v,l,h⟩ := ih y e (fun q => d (q ▸ rfl))
        refine ⟨b::w,u,v,l,?_⟩
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,rfl⟩
        exact Or.inr ⟨rfl,rfl⟩
      cases b <;> cases c
      · contradiction
      · exact ⟨[],y,x,e.symm,Or.inr ⟨rfl,rfl⟩⟩
      · exact ⟨[],x,y,e,Or.inl ⟨rfl,rfl⟩⟩
      contradiction

end Rule30.Copper.GuardSentinel
