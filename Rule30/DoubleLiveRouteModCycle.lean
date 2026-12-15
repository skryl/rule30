import Rule30.DoubleLiveRouteMod

/-!
A controller with a genuinely repeated, data-dependent growth
cycle. Five consecutive transfers from a suitable input use rates
1,3,3,3,3. Their mass multiplier is 81/32. The last controller
and the initial residue are both restored for the next five.
-/
namespace Rule30.Two.Scale.Modular.Seven

def code : Code where
  extra := 0
  states := 1
  period := 6
  initial := 0
  fast q := decide (q=1)
  reload _ y := if y.val=3 then 0 else 1
  accept _ y := decide (y.val=0)

def Stage (k d x : Nat) (q : Fin 2) :=
  mass code k d=x ∧ key code k d=q

variable {k d x t r : Nat} {q : Fin 2}

theorem Stage.next (h : Stage k (2*d) (2*x) q) :
    Stage (k+1) d ((if q=1 then 3 else 1)*x) (if x%7=3 then 0 else 1) := by
  rw [Stage,mass_next,advance,quick,h.1,h.2,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  constructor
  · simp [rate,power,base,code]
  rfl

/-- The returning state is slow. Between two returns, four actual
passes each select fast. The decisions come from residues 1,4,6,2,3. -/
theorem cycle (h : Stage k (32*d) (32*t) 0) (u : 32*t%7=2) :
    Stage (k+1) (16*d) (16*t) 1 ∧ Stage (k+2) (8*d) (24*t) 1 ∧
    Stage (k+3) (4*d) (36*t) 1 ∧ Stage (k+4) (2*d) (54*t) 1 ∧
    Stage (k+5) d (81*t) 0 ∧ 81*t%7=2 := by
  have p : Stage k (2*(16*d)) (2*(16*t)) 0 := by
    rw [show 2*(16*d)=32*d by omega,show 2*(16*t)=32*t by omega];exact h
  have v := p.next
  rw [if_neg (by decide : (0:Fin 2)≠1),Nat.one_mul,if_neg (by omega : 16*t%7≠3)] at v
  refine ⟨v,?_⟩
  rw [show 16*d=2*(8*d) by omega,show 16*t=2*(8*t) by omega] at v
  have w := v.next
  rw [if_pos rfl,if_neg (by omega : 8*t%7≠3),show 3*(8*t)=24*t by omega] at w
  refine ⟨w,?_⟩
  rw [show 8*d=2*(4*d) by omega,show 24*t=2*(12*t) by omega] at w
  have z := w.next
  rw [if_pos rfl,if_neg (by omega : 12*t%7≠3),show 3*(12*t)=36*t by omega] at z
  refine ⟨z,?_⟩
  rw [show 4*d=2*(2*d) by omega,show 36*t=2*(18*t) by omega] at z
  have a := z.next
  rw [if_pos rfl,if_neg (by omega : 18*t%7≠3),show 3*(18*t)=54*t by omega] at a
  refine ⟨a,?_⟩
  rw [show 54*t=2*(27*t) by omega] at a
  have b := a.next
  rw [if_pos rfl,if_pos (by omega : 27*t%7=3),show 3*(27*t)=81*t by omega] at b
  exact ⟨b,by omega⟩

theorem recurring (r k d t : Nat)
    (h : Stage k (32^r*d) (32^r*t) 0) (u : 32^r*t%7=2) :
    Stage (k+5*r) d (81^r*t) 0 ∧ 81^r*t%7=2 := by
  induction r generalizing k d t with
  | zero => simpa using And.intro h u
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at h
    rw [Nat.pow_succ,Nat.mul_assoc] at u
    have g := ih k (d:=32*d) (t:=32*t) h u
    rw [Nat.mul_left_comm] at g
    have f := (cycle g.1 g.2).2.2.2.2
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (81^r),Nat.mul_assoc]
    exact f

def input (r : Nat) := 2*64^r
def amplitude (r : Nat) := 81^r*2^(r+1)

theorem split (r : Nat) :
    input r=32^r*2^(r+1) ∧ input r%7=2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [input,Nat.pow_succ 64,← Nat.mul_assoc,← input,ih.1,Nat.pow_succ 32,Nat.pow_succ 2 (r+1)]
    constructor
    · rw [show 64=32*2 by rfl];ac_rfl
    rw [Nat.mul_mod,← ih.1,ih.2]

theorem restart (r : Nat) : Stage (5*r) (2^(r+1)) (amplitude r) 0 := by
  obtain ⟨v,h⟩ := split r
  rw [v] at h
  have g : Stage 0 (32^r*2^(r+1)) (32^r*2^(r+1)) 0 :=
    ⟨by simp [mass,growth],rfl⟩
  simpa only [Nat.zero_add,amplitude] using (recurring r 0 _ _ g h).1

/-- Arbitrarily many returns on actual Rule 30 installations,
at explicitly counted source and physical times. -/
theorem physical {m : Nat} {z : Row} (b : Ready code m (input r) z) :
    let d := 2^(r+1)
    let s := test (power code) (5*r) false ((0:Key code),phase code 0)
      (amplitude r) 0 false
    let u := Halve.tick (cap (power code) m) (5*r) 0
    iterateSource (step (program code)) (start code (input r)) (cost code (5*r) d)=s ∧
    Rel code s (run z u) ∧ ∀ i<u, ¬Halve.alarm.fires (run z i) := by
  have e : input r=2^(5*r)*2^(r+1) := by
    rw [(split r).1,Nat.pow_mul]
  have l := Nat.pow_pos (n:=r+1) (by decide : 0<2)
  have h := b.enter e l
  have w : Rel code (entry code (5*r) (2^(r+1)))
      (run z (time code m (5*r) (2^(r+1)) 0)) := .test h
  dsimp only
  rw [reached _ _ _ l e]
  unfold entry check quick control at w ⊢
  rw [(restart r).1,(restart r).2] at w ⊢
  refine ⟨rfl,?_,?_⟩
  · simpa only [time,scan,Nat.mul_zero] using w
  intro i v
  apply h.early
  unfold endTick Halve.tick Halve.point at *
  omega

end Rule30.Two.Scale.Modular.Seven
