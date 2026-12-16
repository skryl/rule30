import Rule30.ForwardLoomPlaitWrites

/-! A reference using the identical western commands and the
veto state. The reference is periodic after release. A successful
comparison removes exactly one high on each period thereafter. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly.Home.Nine
open HiddenTile.Holly (Phase)

def Closed (x : Row) (i j n : Nat) := Ready x (plan i j n) 6
def reference (i j n : Nat) := place (supply (control (plan i j n)) 0) 6
def missing (n t : Nat) := ∃k,endAt n≤k ∧ t=period6*k+1438
def Quiet (p : Stream) (a : Phase) :=
  ∀m,¬active (control p m) (state (control p) 0 a m)

variable {x y : Row} {i j k n t : Nat} {p : Stream} {a : Phase}

theorem closed (i j n : Nat) : Closed (reference i j n) i j n := initial _ _ _

theorem vetoLoop (a b : List Bool) (k : Nat) : step (cycle a b k) 6=6 := by
  have h (r : Bool) (u : List Bool) (j : Nat) : step (command r u j) 6=6 := by
    rw [command]
    cases digit u j with
    | none => by_cases q : j<3 <;> simp only [if_pos,if_neg,q] <;> rfl
    | some v => cases r <;> cases v <;> rfl
  rw [cycle]
  split
  · exact h _ _ _
  split
  · exact h _ _ _
  rfl

theorem fixed (i j n k : Nat) :
    eval (plan i j n) 6 k=if k≤13*n then 6 else 0 := by
  induction k with
  | zero => rw [if_pos (by omega)];rfl
  | succ k ih =>
    rw [eval,ih,plan,render]
    by_cases h : k<13*n
    · rw [if_pos h,if_pos (by omega),if_pos (by omega),vetoLoop]
    rw [if_neg h]
    by_cases e : k=13*n
    · rw [if_pos e,if_pos (by omega),if_neg (by omega)];rfl
    rw [if_neg e,if_neg (by omega),if_neg (by omega)];rfl

theorem off (i j n : Nat) : Quiet (plan i j n) 6 := by
  intro m h
  obtain ⟨k,_,_,e⟩ := (probeAt _ _ _).mp h
  rw [fixed] at e
  split at e <;> contradiction

theorem silence (g : Ready x p a) (u : Quiet p a) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  rintro ⟨m,_,e⟩
  exact u m e

theorem Closed.loop (g : Closed x i j n) (t : Nat) :
    run x (period6*(endAt n+1)+t) sensor=run x (period6*endAt n+t) sensor := by
  have a := Ready.after g (endAt n+1)
  have b := Ready.after g (endAt n)
  rw [Nat.mul_succ 6,fixed,if_neg (by unfold endAt;omega),Aligned,(repeats _ _ _).same] at a
  rw [fixed,if_neg (by unfold endAt;omega)] at b
  rw [run_add,run_add x]
  exact Seven.commonTrace (f:=control (plan i j n)) (n:=6*endAt n) (i:=0) a b t

theorem level (g : Ready x (plan i j n) a) (l : endAt n≤k) :
    run x (period6*k+1438) sensor=decide (eval (plan i j n) a k≠4) := by
  have e : control (plan i j n) (6*k)=opcode 5 := by
    rw [control,show 6*k/6=k by omega,show 6*k%6=0 by omega,(listening _ _ _ _).mpr l]
    rfl
  rw [show period6*k+1438=anchor (6*k)+486 by unfold period6 anchor period;omega,
    Aligned.hears g _ _ (by decide),computed,e,heard,
    show HiddenTile.Holly.cost (opcode 5).pre=5 by rfl,show rhythm 5 486=true by decide]
  by_cases u : eval (plan i j n) a k=4
  · rw [if_pos ⟨(mark _).mpr u,rfl⟩,u];decide
  rw [if_neg (fun w => u ((mark _).mp w.1)),decide_eq_true u]

theorem Loaded.loss (g : Loaded x i j n) (h : Closed y i j n) (t : Nat) :
    run x t sensor≠run y t sensor ↔ intact i j n=true ∧ missing n t := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro l
    apply u
    apply Aligned.trace g h
    intro m e
    apply iff_of_false _ (off _ _ _ m)
    intro w
    obtain ⟨a,rfl,b,c⟩ := (selected _ _ _ _).mp w
    exact l ⟨c,a,b,by unfold period at e;unfold period6;omega⟩
  rintro ⟨u,a,v,rfl⟩
  rw [level g v,level h v,latched _ _ v,u,fixed,if_neg (by unfold endAt at v;omega)]
  decide

end Rule30.ForwardLoom.Plait
