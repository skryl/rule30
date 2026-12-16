import Rule30.WatchHeadCanalConfluence

/-! A 153 pad at sites 32 through 41. The steering lane still
travels past the detector even in every edited history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
open Flare.Retry
open Quick.Seven.Library.Steer (base wall Present)
open Fast (Top)

def put (z : Nat) : Row := fun i =>
  if i<0 then Quick.Seven.Library.Steer.base i else if i<42 then (0x99aa9c7f2a:Nat).testBit i.toNat
  else z.testBit (i-42).toNat

def board (a b : Bool) := put (Dyad.fuel a b)

def changeCell (x : Row) (i : Nat) (p : Bool) :=
  if p then Flare.Copy.flip x ↑i else x

theorem untouched (x : Row) (i : Nat) (p : Bool) (j : Int) (g : j≠↑i) :
    changeCell x i p j=x j := by
  cases p <;> simp [changeCell,Flare.Copy.flip,g]

namespace Trial
variable (c : Trial)

theorem prepared : Present (board c.a c.b) 0 true := by
  constructor
  · intro i hi
    rw [board,put,if_pos hi,Quick.Seven.Library.Steer.wall,Int.sub_zero]
  intro i hi
  change i<32 at hi
  rw [board,put,if_neg (by omega),if_pos (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]
  exact (show ∀ i : Fin 32,(0xaa9c7f2a:Nat).testBit i.val=(0x99aa9c7f2a:Nat).testBit i.val
    by decide +kernel) ⟨i,hi⟩

theorem upper : Top (board c.a c.b) 42 (Dyad.fuel c.a c.b) := by
  intro i
  rw [board,put,if_neg (by omega),if_neg (by omega),show (42+↑i-(42:Int)).toNat=i by omega]

theorem beginTop : Top (board c.a c.b) (-10) c.seed := by
  intro i
  rw [board,seed,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : i<52
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    have g : ∀ i : Fin 52,put 0 (-10+↑i.val)=(0x266aa71fca8c2:Nat).testBit i.val :=
      by decide +kernel
    rw [←g ⟨i,h⟩]
    simp only [put,if_pos (show -10+(↑i:Int)<42 by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x266aa71fca8c2<2^52)
    (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,put,if_neg (by omega),if_neg (by omega),show (-10+↑i-(42:Int)).toNat=i-52 by omega]

theorem order : 0<c.e ∧ c.e<c.f ∧ c.f≤1670 ∧
    c.e+44≤c.first ∧ c.f+44≤c.left ∧ c.left<c.right := by
  rcases c with ⟨a,b,u,v,w⟩
  cases a <;> cases b <;> dsimp [e,f,first,left,right] <;> decide

def revise (t : Nat) (x : Row) :=
  if t==c.e then changeCell x c.first c.u
  else if t==c.f then changeCell (changeCell x c.right c.v) c.left c.w
  else x

def history : Nat → Row
  | 0 => board c.a c.b
  | t+1 => c.revise (t+1) (Rule30.step (history t))

theorem idle {t : Nat} (h : t≠c.e) (g : t≠c.f) (x : Row) :
    c.revise t x=x := by simp [revise,h,g]

private theorem protectedStep (t : Nat) (i : Int) (l : i<↑(t/11:Nat)+44) :
    c.history (t+1) i=Rule30.step (c.history t) i := by
  obtain ⟨_,_,_,r,s,u⟩ := c.order
  rw [history,revise]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [untouched _ _ _ _ (by omega)]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [untouched _ _ _ _ (by omega),untouched _ _ _ _ (by omega)]
  rfl

private theorem segment (k r : Nat) (l : r≤11) (i : Int) (g : i+↑r<↑k+44) :
    c.history (11*k+r) i=run (c.history (11*k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [←Nat.add_assoc,protectedStep c _ _ (by omega),run,Rule30.step,Rule30.step]
    rw [ih (by omega) _ (by omega),ih (by omega) i (by omega),ih (by omega) _ (by omega)]

theorem front (k : Nat) : Present (c.history (11*k)) ↑k true := by
  induction k with
  | zero => exact c.prepared
  | succ k ih =>
    have h : Present (run (c.history (11*k)) 11) (↑k+1) true := ih.next
    rw [Nat.mul_succ,Int.natCast_succ]
    constructor
    · intro i hi
      rw [segment c _ _ (by decide) _ (by omega)]
      exact h.below i hi
    intro i hi
    change i<32 at hi
    rw [segment c _ _ (by decide) _ (by omega)]
    exact h.window i hi

theorem wind (t : Nat) : Anchor.Wind (c.history t) t := by
  obtain ⟨k,r,l,rfl⟩ : ∃k r,r<11 ∧ t=11*k+r := ⟨t/11,t%11,by omega,by omega⟩
  have h := Anchor.field (c.front k) l
  constructor
  · rw [segment c _ _ (by omega) _ (by omega)]
    exact h.1
  intro i hi
  rw [segment c _ _ (by omega) _ (by omega)]
  exact h.2 i hi

end Trial

theorem ordinary (a b : Bool) :
    (Trial.mk a b false false false).history=run (board a b) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [Trial.history,Trial.revise,ih,run,changeCell]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
