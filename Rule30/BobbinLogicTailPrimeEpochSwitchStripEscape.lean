import Rule30.BobbinLogicTailPrimeEpochSwitchStripTiming

/-! A bounded potential for intervals avoiding a nonzero 00 branch.
Such intervals cannot account for unbounded growth. -/
namespace Rule30.WriteChain.Strip

def Retry (w : Word) := Ready w ∧ Test w=true

def High (w : Word) := atBit w 0=true ∧ atBit w 1=true ∧ atBit w 2=false

def score (w : Word) := w.length + (atBit w 0).toNat

variable {w : Word}

theorem scored (w : Word) : w.length≤score w ∧ score w≤w.length+1 := by
  rw [score]
  cases atBit w 0 <;> simp

theorem accounting (w : Word) :
    (tick w).length+2*skip w=w.length+1 := by
  have p : pad (skip w) (tick w)=raw true w := join _
  have a := congrArg List.length p
  rw [padSize,rawSize] at a
  exact a

theorem highRetry (a : atBit w 0=true) (b : atBit w 1=true) (c : atBit w 2=false) :
    Retry (tick w) := by
  have z := sign w fun p => by simp [b] at p
  rw [holds z]
  simp only [Retry,Ready,Test,atRaw,atBit,a,b,c]
  cases atBit w 3 <;> cases atBit w 4 <;> decide

theorem Pair.released (h : Pair w false false) (s : skip (tick w)=1)
    (a : atBit (tick (tick w)) 0=true) : High (tick (tick w)) := by
  have e : pad (skip (tick w)) (tick (tick w))=raw true (tick w) := join _
  rw [s] at e
  have eq (i : Nat) :
      atBit (tick (tick w)) i=atBit (raw true (raw true w)) (i+2) := by
    rw [←holds h.1.still,←e]
    rfl
  refine ⟨a,?_,?_⟩
  · rw [eq] at a ⊢
    simp only [atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2] at a ⊢
    cases p : atBit w 4 <;> rw [p] at a
    · contradiction
    · rfl
  rw [eq] at a ⊢
  simp only [atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2] at a ⊢
  cases p : atBit w 4 <;> rw [p] at a
  · contradiction
  · cases atBit w 5 <;> cases atBit w 6 <;> decide

theorem Pair.single (h : Pair w false false) (s : skip (tick w)=1)
    (a : atBit (tick (tick w)) 0=true) : Retry (tick (tick (tick w))) := by
  obtain ⟨u,v,c⟩ := h.released s a
  exact highRetry u v c

theorem controlled (h : normal w) (a : ¬Retry w) (b : ¬Retry (tick (tick (tick w)))) :
    score (tick w)≤score w ∨ score (tick (tick w))≤score w := by
  have l := accounting w
  have k := accounting (tick w)
  have p := scored w
  have q := scored (tick w)
  have r := scored (tick (tick w))
  by_cases e : 0<skip w
  · left;omega
  have s : skip w=0 := by omega
  cases u : atBit w 0 with
  | true =>
    left
    have z : atBit (tick w) 0=false := by rw [holds s,atRaw,atBit,u];rfl
    rw [score,score,z,u]
    simp
    omega
  | false =>
    right
    have d : Ready w := by
      refine ⟨u,?_⟩
      cases g : atBit w 1 with
      | false => rfl
      | true => exact False.elim (h.miss.elim (fun x => x u) (fun x => x g))
    have g : Test w=false := by
      cases v : Test w with
      | false => rfl
      | true => exact False.elim (a ⟨d,v⟩)
    have f : Pair w false false := ⟨d,by simpa [Test] using g⟩
    have m := f.xx
    by_cases y : skip (tick w)=1
    · have t : atBit (tick (tick w)) 0=false := by
        cases v : atBit (tick (tick w)) 0 with
        | false => rfl
        | true => exact False.elim (b (f.single y v))
      rw [score,t]
      simp
      omega
    omega

theorem limited (h : normal w) (a : ∀t,¬Retry (evolve w t)) (n : Nat) :
    score (evolve w n)≤score w+2 := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases n with
    | zero => rw [evolve];omega
    | succ n =>
      cases n with
      | zero =>
        have p := scored w
        have q := scored (tick w)
        have l := accounting w
        change score (tick w)≤_
        omega
      | succ n =>
        have g (s t : Nat) : ¬Retry (evolve (evolve w s) t) := by rw [←add];exact a _
        rcases controlled h (a 0) (a 3) with c|c
        · have b := ih (n+1) (by omega) (h.always 1) (g 1)
          rw [←add,show 1+(n+1)=n+1+1 by omega] at b
          exact Nat.le_trans b (Nat.add_le_add_right c _)
        have b := ih n (by omega) (h.always 2) (g 2)
        rw [←add,show 2+n=n+1+1 by omega] at b
        exact Nat.le_trans b (Nat.add_le_add_right c _)

end Rule30.WriteChain.Strip
