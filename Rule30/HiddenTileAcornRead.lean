import Rule30.HiddenTileAcornPeriod

/-! A direct finite calculation on the ordinary orbit. The recurrence
for the western bit follows from the invariant on the actual row. -/
namespace Rule30.HiddenTile.Acorn

variable {x : Row} {w z : Nat}

theorem Armed.wall (a : Armed x) (t : Nat) : West (run x t) (t%22) := by
  let p := t%22
  let y := run x (22*(t/22))
  have b : State y 0 (reg x (t/22)) := a.ready _
  have u : run x t=run y p := by unfold y p;rw [←run_add,show 22*(t/22)+t%22=t by omega]
  rw [u]
  change West (run y p) p
  by_cases l : p≤20
  · exact (b.wait l).1
  rw [show p=21 by unfold p at *;omega]
  exact b.sample.1

def walk (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => packed (clock (t%22)) (walk z t)

theorem Reads.after (h : Reads x w z) (a : Armed x) {t : Nat} (l : t≤w) :
    Reads (run x t) (w-t) (walk z t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have g := ih (by omega)
    rw [show w-t=w-(t+1)+1 by omega] at g
    rw [run,walk,←(a.wall t).pin]
    exact g.next

theorem Reads.ready (h : Reads x w z) (l : 10≤w) (b : West x 0)
    (g : inside 0 (z.testBit 1) (z%1024)=true) : Armed x := by
  have r : Reads x 10 z := fun i v => h i (by omega)
  unfold Armed State
  rw [r.value,show x 1=z.testBit 1 from r 1 (by decide)]
  exact ⟨b,g⟩

theorem row.ready (z : Nat) (g : inside 0 (z.testBit 1) (z%1024)=true) :
    Armed (row z) := (row.reads z 10).ready (by decide) (row.western z) g

def toggle (x : Row) (j : Int) (i : Int) := if i=j then !(x i) else x i

theorem Reads.change (h : Reads x w z) (j : Nat) :
    Reads (toggle x j) w (z ^^^ 2^j) := by
  intro i v
  rw [toggle,h i v,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=j
  · simp [l]
  simp [l,Ne.symm l];omega

theorem West.change {p : Nat} (b : West x p) (j : Nat) : West (toggle x j) p := by
  intro i
  rw [toggle,if_neg (by omega),b]

end Rule30.HiddenTile.Acorn
