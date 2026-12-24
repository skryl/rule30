import Rule30.BobbinLogicTailPrimeEpochSwitchStripComparePorts

/-! Define a read-only walk by two nearby bits of the physical row.
The next reference frame is always one of the same three fixed
translations, or the terminal frame if both tests are zero. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Loop

def ticks (u r : Bool) : Nat := (if u then 32 else 0)+(if r then 16 else 0)

def shift (u r : Bool) : Int := (if r then 16 else 0)-(if u then 16 else 0)

def step (x : Row) := frame x (ticks (p x) (q x)) (shift (p x) (q x))

def walk (x : Row) : Nat → Row
  | 0 => x
  | k+1 => step (walk x k)

private theorem more (a k : Nat) :
    min a (k+1)=min a k+(if 0<a-k then 1 else 0) := by
  split <;> omega

theorem cost (a b k : Nat) :
    elapsed a b k+ticks (decide (0<a-k)) (decide (0<b-k))=elapsed a b (k+1) := by
  simp only [elapsed,stages,distance,ticks,more,decide_eq_true_eq]
  split <;> split <;> omega

theorem move (a b k : Nat) :
    position a b k+shift (decide (0<a-k)) (decide (0<b-k))=position a b (k+1) := by
  simp only [position,shift,more,decide_eq_true_eq]
  split <;> split <;> omega

theorem physical {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) : walk x k=checkpoint x a b k := by
  induction k with
  | zero =>
    funext j
    simp [walk,checkpoint,frame,elapsed,stages,distance,position,Rule30.run]
  | succ k ih =>
    have g := tests (reduced h k)
    rw [walk,ih,step,g.1,g.2,checkpoint,compose,cost,move]
    rfl

theorem survives {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) :
    ready (walk x k) (a-k) (b-k) d (store true d v (stages a b k)) := by
  rw [physical h]
  exact reduced h k

theorem signals {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) : p (walk x k)=decide (k<a) ∧ q (walk x k)=decide (k<b) := by
  have g := tests (survives h k)
  simpa only [Nat.sub_pos_iff_lt] using g

theorem exit {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) : ticks (p (walk x k)) (q (walk x k))=0 ↔ max a b≤k := by
  rw [(signals h k).1,(signals h k).2,ticks]
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem final {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v) :
    let y := walk x (max a b)
    y=frame x (32*a+16*b) (16*↑b-16*↑a) ∧
      ready y 0 0 d (store true d v (distance a b)) ∧ write y=(d,d) := by
  dsimp only
  have g := survives h (max a b)
  rw [show a-max a b=0 by omega,show b-max a b=0 by omega,stages,
    show min a (max a b)=a by omega,show min b (max a b)=b by omega] at g
  refine ⟨?_,g,?_⟩
  · rw [physical h,checkpoint,elapsed,stages,position,
      show min a (max a b)=a by omega,show min b (max a b)=b by omega,
      show 8*distance a b=32*a+16*b by unfold distance;omega]
  rw [(outputs g).2.2,(tests g).1,(tests g).2]
  cases d <;> rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Loop
