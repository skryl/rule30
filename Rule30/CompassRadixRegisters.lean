import Rule30.CompassRadixReturns

/-!
The lower i digits hold a countdown Y with automatic reload.
The other digits hold an arbitrary unbounded X. A full carry
increments X and the lower digits return to the loaded maximum.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (Words)

def scale (w n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (maximum n w+1)*scale (w+1) (n >>> (w+1)) i

def pair (m c : Nat) : Words := ⟨c/m,m-1-c%m⟩
def registers (w i n : Nat) := pair (scale w n i) (value w n)
def execute (m : Nat) (u : Words) (zero : Bool) : Words :=
  if zero then ⟨u.x+1,m-1⟩ else ⟨u.x,u.y-1⟩

theorem stored {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    scale w (rank w p c) i=modulus w p i := by
  induction i generalizing w p c with
  | zero => rfl
  | succ i ih => rw [scale,modulus,(first a p c).1,tailRank a,ih (Nat.succ_pos _)]

theorem read {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    registers w i (rank w p c)=pair (modulus w p i) c := by
  rw [registers,stored a,recover a]

theorem parts {m d : Nat} (g : d<m) (x : Nat) :
    pair m (m*x+d)=⟨x,m-1-d⟩ := by
  rw [pair,Nat.mul_add_mod,Nat.mod_eq_of_lt g,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt g,Nat.add_zero x]

theorem multiple {m : Nat} (a : 0<m) (c : Nat) : m ∣ c+1 ↔ (pair m c).y=0 := by
  let p : Program := [m-1]
  have u : top m p+1=m := by simp [top,p];omega
  have v := carried m p c
  rw [u,show top m p=m-1 by omega] at v
  rw [v,pair]
  have := Nat.mod_lt c a
  dsimp only;omega

theorem arithmetic {m : Nat} (a : 0<m) (c : Nat) :
    pair m (c+1)=execute m (pair m c) (decide (m ∣ c+1)) := by
  let x := c/m
  let d := c%m
  have b : d<m := Nat.mod_lt c a
  have f : m*x+d=c := Nat.div_add_mod _ _
  have e : pair m c=⟨x,m-1-d⟩ := f ▸ parts b x
  have test : decide (m ∣ c+1)=decide (m-1-d=0) := decide_eq_decide.mpr (multiple a c)
  rw [test,e,execute]
  by_cases u : d+1<m
  · have y : c+1=m*x+(d+1) := by omega
    rw [y,parts u]
    simp [show m-1-d≠0 by omega];omega
  have y : c+1=m*(x+1)+0 := by rw [Nat.mul_succ];omega
  rw [y,parts a]
  simp [show m-1-d=0 by omega]

theorem update {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    let m := modulus w p i
    let u := registers w i (rank w p c)
    registers w i (rank w p (c+1))=execute m u (decide (u.y=0)) := by
  dsimp only
  rw [read a,read a,←decide_eq_decide.mpr (multiple (positive w p i) c)]
  exact arithmetic (positive w p i) c

theorem instruction (q : Panel) {w : Nat} (a : 0<w) (p : Program) (c i t : Nat) :
    let n := rank w p c
    let v := rank w p (c+1)
    let u := registers w i n
    q.crosses w (q.row n) t (start w i)=
      (if t=q.span n v then some (decide (u.y=0)) else none) ∧
    registers w i v=execute (scale w n i) u (decide (u.y=0)) := by
  dsimp only
  refine ⟨?_,by rw [stored a];exact update a p c i⟩
  rw [feedback q a,read a,decide_eq_decide.mpr (multiple (positive w p i) c)]

end Rule30.Rotor.Front.Pair.Compass.Radix
