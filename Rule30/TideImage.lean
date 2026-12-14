import Rule30.TideRank

namespace Rule30.Tide.Rating

variable {t w v d a : Nat} {i j : Int} {x : Row}

theorem Fits.prepend (h : Fits x i w v) :
    Fits x (i-1) (w+1) (push (x (i-1)) v) := by
  intro k l
  cases k with
  | zero => rw [push0,Int.natCast_zero,Int.add_zero]
  | succ k =>
    rw [push1,show i-1+↑(k+1:Nat)=i+↑k by omega,h _ (by omega)]

theorem Fits.image (h : Fits x i w v) (c : Cut x t i) :
    Fits (step x) (i-1) w (update (phase t i) v) := by
  have e := h.prepend.prepend
  rw [c.before (i-1) (by omega),c.before (i-1-1) (by omega)] at e
  have l : substrate t (i-1-1)=ink (phase t i+22) := by
    rw [substrate,show phase t (i-1-1)=(phase t i+22)%42 by unfold phase;omega,reduced]
  rw [l,substrate,back,reduced] at e
  intro k hk
  simp only [step,update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [←e k (by omega),←e (1+k) (by omega),←e (2+k) (by omega)]
  unfold localRule
  rw [show i-1+↑k-1=i-1-1+↑k by omega,
      show i-1+↑k=i-1-1+↑(1+k:Nat) by omega,
      show i-1-1+↑(1+k:Nat)+1=i-1-1+↑(2+k:Nat) by omega]

theorem relative (t : Nat) (i : Int) (r : Nat) :
    phase (t+1) (i-1+↑r)=(phase t i+31+10*r)%42 := by
  unfold phase
  omega

theorem Fits.locate (h : Fits (step x) (i-1) w v) (g : Cut (step x) (t+1) j)
    (r n : Nat) (a : i-1+↑r≤j) (b : r+n≤w)
    (m : miss (phase t i) v r n < r+n) :
    j=i-1+↑(miss (phase t i) v r n) := by
  induction n generalizing r with
  | zero => simp [miss] at m
  | succ n ih =>
    have k := h r (by omega)
    have l : substrate (t+1) (i-1+↑r)=ink (phase t i+31+10*r) := by
      rw [substrate,relative,reduced]
    rw [miss] at m ⊢
    split at m
    next e =>
      have z : i-1+↑r≠j := by
        intro z
        apply g.different
        rw [←z,k,l,e]
      rw [if_pos e]
      exact ih (r+1) (by omega) (by omega) (by omega)
    next e =>
      rw [if_neg e]
      have z : ¬i-1+↑r<j := by
        intro z
        exact e (k.symm.trans ((g.before _ z).trans l))
      omega

def High (x : Row) (t : Nat) (i : Int) : Prop :=
  enabled (phase t i)=true ∧ x (i+1)=false ∧ x (i+2)=false

theorem Fits.firing (h : Fits x i w v) (r : hit (phase t i) w v=true) : High x t i := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at r
  exact ⟨r.1.1.2,(h 1 (by omega)).trans r.1.2,(h 2 (by omega)).trans r.2⟩

theorem Fits.leaf (h : Fits x i w v) (c : Cut x t i) (g : Cut (step x) (t+1) j)
    (f : validate a (phase t i) v w=true) (off : ¬High x t i) :
    score (step x) (t+1) j < value a := by
  simp only [validate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  rcases f with p|⟨m,r⟩
  · exact (off (h.firing p)).elim
  have im := h.image c
  let s := miss (phase t i) (update (phase t i) v) 0 w
  have eq : j=i-1+↑s := im.locate g 0 w
    (by simpa using c.speed g) (by omega) (by simpa using m)
  have low := (im.drop (s+1)).bound depth ((phase t i+31+10*s)%42)
  rw [score,eq,relative,show i-1+↑s+1=i-1+↑(s+1:Nat) by omega]
  exact Nat.lt_of_le_of_lt low r

theorem Fits.descend (h : Fits x i w v) (c : Cut x t i) (g : Cut (step x) (t+1) j)
    (f : check d a (phase t i) v w=true) (off : ¬High x t i) :
    score (step x) (t+1) j < lookup x d a (i+↑w) := by
  induction d generalizing a w v with
  | zero => exact h.leaf c g f off
  | succ d ih =>
    rw [check] at f
    rw [lookup]
    by_cases e : child a=0
    · simp only [e,if_true] at f ⊢
      exact h.leaf c g f off
    simp only [if_neg e,Bool.and_eq_true] at f ⊢
    have y := h.extend
    rw [show i+↑w+1=i+↑(w+1:Nat) by omega]
    cases b : x (i+↑w)
    · rw [b] at y
      exact ih y f.1
    rw [b] at y
    exact ih y f.2

theorem lower (c : Cut x t i) (g : Cut (step x) (t+1) j) (off : ¬High x t i) :
    score (step x) (t+1) j < score x t i := by
  have h : Fits x i 1 (!ink (phase t i)).toNat := by
    intro k l
    rw [show k=0 by omega,Int.natCast_zero,Int.add_zero,c.first,substrate]
    cases ink (phase t i) <;> rfl
  exact h.descend c g (certified ⟨_,small t i⟩) off

end Rule30.Tide.Rating
