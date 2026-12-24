import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderRun

/-! A fourteen-site lead followed by a period-fourteen western
background restores the same receiver with the opposite bit after
five ticks. Repetition needs no further instructions. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order
open Carrier (Agree ray)

theorem periodic (i j : Int) (g : i%14=j%14) : wall i=wall j := by
  rw [wall,wall,show (-i)%14=(-j)%14 by omega]

private theorem move {i : Int} :
    localRule (wall (i-2)) (wall (i-1)) (wall i)=wall (i+8) := by
  have f : ∀k : Fin 14, localRule (wall (↑k.val-2)) (wall (↑k.val-1)) (wall k.val)=
      wall (↑k.val+8) := by decide +kernel
  let k : Fin 14 := ⟨(i%14).toNat,by omega⟩
  have h : (k.val:Int)=i%14 := by change ↑(i%14).toNat=i%14;omega
  rw [periodic (i-2) (↑k.val-2) (by omega),periodic (i-1) (↑k.val-1) (by omega),
    periodic i k.val (by omega),periodic (i+8) (↑k.val+8) (by omega)]
  exact f k

theorem drift (t : Nat) (i : Int) : ray wall t i=wall (i+8*↑t) := by
  induction t generalizing i with
  | zero => simp [ray,Rule30.run]
  | succ t ih =>
    rw [Carrier.advance,ih,ih,ih,show i-2+8*↑t=i+8*↑t-2 by omega,
      show i-1+8*↑t=i+8*↑t-1 by omega,move,
      show i+8*↑t+8=i+8*↑(t+1:Nat) by omega]

private theorem through (j : Int) (l : j≤0) : ray terminal 5 j=terminal (-2+j) := by
  by_cases g : j≤ -14
  · have b : Agree (-14) terminal wall :=
      fun i h => by rw [terminal,if_neg (by omega)]
    rw [b.after 5 j g,drift,terminal,if_neg (by omega)]
    exact periodic _ _ (by omega)
  have table : ∀k : Fin 14, ray terminal 5 (-↑k.val)=terminal (-2+ -↑k.val) := by
    decide +kernel
  let n : Fin 14 := ⟨(-j).toNat,by omega⟩
  have f := table n
  rw [show -(n.val:Int)=j by change -↑(-j).toNat=j;omega] at f
  exact f

private theorem command {x : Row} (h : Agree 0 x terminal) (i : Nat) :
    head (ray x i)=head (ray terminal i) := by
  rw [head,head,h.after i _ (by decide),h.after i _ (by decide)]

private theorem scanNext (x : Row) (i : Nat) :
    scan (ray x (i+1))=step (scan (ray x i)) (head (ray x i)) := by
  rw [Carrier.add,nextCells]

private theorem passes {x : Row} {q : Bool} (h : valid x [] q) :
    scan (ray x 5)=carry (!q) := by
  have a : Agree 0 x terminal := h.1
  have g := h.2
  rw [show (5:Nat)=4+1 by rfl,scanNext x 4,scanNext x 3,scanNext x 2,
    scanNext x 1,scanNext x 0,command a 0,command a 1,command a 2,
    command a 3,command a 4,show ray x 0=x by funext j;simp [ray,Rule30.run]]
  generalize scan x=v at g ⊢
  obtain ⟨r,h,j,k⟩ := v
  change r=q ∧ h=true at g
  obtain ⟨rfl,rfl⟩ := g
  cases r <;> cases j <;> cases k <;> rfl

theorem repeatBit {x : Row} {q : Bool} (h : valid x [] q) :
    valid (shift (ray x 5) 2) [] (!q) := by
  have a : Agree 0 x terminal := h.1
  have v := passes h
  rw [scan,carry,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at v
  refine ⟨?_,v.2.2⟩
  intro j l
  by_cases b : j=0
  · subst j;exact v.2.1
  by_cases c : j= -1
  · subst j;exact v.1
  rw [shift,a.after 5 _ (by omega),through _ (by omega),show (-2:Int)+(2+j)=j by omega]
  rfl

def flip (q : Bool) (n : Nat) := q ^^ decide (n%2=1)

theorem endless {x : Row} {q : Bool} (h : valid x [] q) (n : Nat) :
    valid (shift (ray x (5*n)) (2*↑n)) [] (flip q n) := by
  induction n with
  | zero =>
    rw [show shift (ray x (5*0)) (2*↑(0:Nat))=x by
      funext j;simp [shift,ray,Rule30.run]]
    cases q <;> exact h
  | succ n ih =>
    have f := repeatBit ih
    have u : shift (ray (shift (ray x (5*n)) (2*↑n)) 5) 2=
        shift (ray x (5*(n+1))) (2*↑(n+1:Nat)) := by
      funext j
      rw [translate,←Carrier.add,Nat.mul_succ,shift,shift,shift,
        show 2*↑n+(2+j)=(2:Int)*↑(n+1:Nat)+j by omega]
    have k : (!flip q n)=flip q (n+1) := by
      unfold flip
      by_cases l : n%2=1
      · rw [decide_eq_true l,decide_eq_false (by omega)];cases q <;> rfl
      rw [decide_eq_false l,decide_eq_true (by omega)]
      cases q <;> rfl
    rw [k,u] at f
    exact f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
