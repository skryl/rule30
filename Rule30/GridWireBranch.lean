import Rule30.GridWirePositive

/-!
The interrupted oscillator is itself an operand of further writes.
An equal pair at site 1 and a broken delay pattern at site 2 give
two independent detectors of the first change. The two simple tests
need no external phase information.
-/
namespace Rule30.Grid.Wire.Beat
open Head (lag operand differs)

def repeatDelay (x : Row) (t : Nat) :=
  lag (run x t) 1=lag (run x (t+2)) 1

theorem alternating (t : Nat) : lag (clock t) 1≠lag (clock (t+2)) 1 := by
  rw [(cycle t).2.1,(cycle _).2.1]
  split <;> split <;> omega

theorem first_switch {w : Digits} {k : Nat} (h : source w 0 k) :
    repeatDelay (load w) k ∧ ∀ t<k,¬repeatDelay (load w) t := by
  have g : ∀ t<k+2,lag (run (load w) t) 1=lag (clock t) 1 := by
    intro t l
    rw [lag,lag,(front h t).2 _ (by omega)]
  constructor
  · rw [repeatDelay,g _ (by omega)]
    have p := (front h (k+2)).1
    rw [show -↑k+↑(k+2:Nat)=(1:Int)+1 by omega] at p
    have f := alternating k
    unfold lag at *
    exact (show ∀ a b c : Bool,a≠b →
      (if c then (2:Nat) else 1)≠(if b then 2 else 1) →
      (if c then (2:Nat) else 1)=(if a then 2 else 1) by decide) _ _ _ p f
  intro t l
  rw [repeatDelay,g _ (by omega),g _ (by omega)]
  exact alternating t

theorem disrupted (w : Digits) : (∃ t,repeatDelay (load w) t) ↔ ∃ k,w k=true := by
  constructor
  · rintro ⟨t,h⟩
    by_cases g : ∃ k,w k=true
    · exact g
    rw [repeatDelay,empty g,runs,runs] at h
    exact False.elim (alternating t h)
  intro g
  obtain ⟨k,h⟩ := first_digit g
  exact ⟨k,(first_switch h).1⟩

theorem difference {w v : Digits} {k : Nat} (h : differs w v k) :
    Rightmost (load w) (load v) (-↑k) := by
  constructor
  · rw [literal,literal]
    exact (show ∀ a b c : Bool,b≠c → (a ^^ b)≠(a ^^ c) by decide) _ _ _ h.1
  intro i l
  by_cases e : i≤0
  · rw [load,load,if_pos e,if_pos e,h.2 _ (by omega)]
  rw [load,load,if_neg e,if_neg e]

theorem choice {w v : Digits} {k : Nat} (h : differs w v k) :
    (∀ t<k+2,lag (run (load w) t) 1=lag (run (load v) t) 1) ∧
      lag (run (load w) (k+2)) 1≠lag (run (load v) (k+2)) 1 := by
  constructor
  · intro t l
    rw [lag,lag,((difference h).after t).2 _ (by omega)]
  have q := ((difference h).after (k+2)).1
  rw [show -↑k+↑(k+2:Nat)=(1:Int)+1 by omega] at q
  exact (show ∀ a b : Bool,a≠b → (if a then (2:Nat) else 1)≠(if b then 2 else 1)
    by decide) _ _ q

/-- The indicated newly arrived bit can have arbitrary data before
and after it. The operand is the actual value assembled by the
evolution. The test compares different literal tapes, with no edit
to either evolution. -/
theorem fresh {w v : Digits} {k : Nat}
    (h : differs w v (k+lag (run (load w) (k+1)) 1)) :
    let x := load w
    let y := load v
    let t := k+1
    let r := lag (run x t) 1
    (∀ u<t+r,run x u 1=run y u 1) ∧ lag (run y t) 1=r ∧
      operand (run x t) 1≠operand (run y t) 1 ∧ run x (t+r) 1≠run y (t+r) 1 := by
  let x := load w
  let y := load v
  let t := k+1
  let r := lag (run x t) 1
  have b : 0<r := (Head.bounds _ _).1
  have p : Rightmost x y (-↑(k+r)) := difference h
  have same : ∀ u<t+r,run x u 1=run y u 1 := by
    intro u l
    exact (p.after u).2 _ (by unfold t at *;omega)
  have f := (p.after (t+r)).1
  rw [show -↑(k+r)+↑(t+r)=(1:Int) by unfold t;omega] at f
  have g : r=lag (run y t) 1 := (choice h).1 t (by unfold t;omega)
  refine ⟨same,g.symm,?_,f⟩
  intro e
  apply f
  have z := Head.execute y 1 t
  have d := Head.execute x 1 t
  rw [←g] at z
  rw [same t (by omega),e] at d
  exact d.trans z.symm

/-- An arbitrarily long chain on one fixed column. Each link uses
the previous output, a newly arrived digit and a selector generated
by this same evolution. The dates pick out dependencies for the
proof. Neither detector evaluates them. -/
theorem successive (w : Digits) (k : Nat) :
    let x := load w
    let t := Head.time x 1 1 k
    let u := Head.time x 1 1 (k+1)
    1+k≤t ∧ t<u ∧ u≤t+2 ∧
    run x u 1=(run x t 1 ^^ operand (run x t) 1) ∧
    run (DelayWord.replace (run x t) 1 (!run x t 1)) (lag (run x t) 1) 1= !run x u 1 ∧
    ∀ v,differs w v (u-1) →
      (∀ s<u,run x s 1=run (load v) s 1) ∧
      lag (run (load v) t) 1=lag (run x t) 1 ∧
      operand (run x t) 1≠operand (run (load v) t) 1 ∧
      run x u 1≠run (load v) u 1 := by
  let x := load w
  let t := Head.time x 1 1 k
  let r := lag (run x t) 1
  have l : 1+k≤t := (Head.speed x 1 1 k).1
  have b : 1≤r ∧ r≤2 := Head.bounds _ _
  have z := Head.chain x 1 1 k
  refine ⟨l,show t<t+r by omega,show t+r≤t+2 by omega,z.1,z.2,?_⟩
  intro v h
  change differs w v (t+r-1) at h
  obtain ⟨j,q⟩ : ∃ j,t=j+1 := ⟨t-1,by omega⟩
  rw [show t+r-1=j+r by omega] at h
  unfold r at h
  rw [q] at h
  change (∀ s<t+r,run x s 1=run (load v) s 1) ∧
      lag (run (load v) t) 1=r ∧ operand (run x t) 1≠operand (run (load v) t) 1 ∧
      run x (t+r) 1≠run (load v) (t+r) 1
  unfold r
  rw [q]
  exact fresh h

end Rule30.Grid.Wire.Beat
