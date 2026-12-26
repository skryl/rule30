import Rule30.SuccinctWestCubeCounterClean

/-! Any number of additional western sites can be protected for a
common return. Each extra site costs at most one doubling. This
gives upper bounds on moving periods and makes no lower-bound
claim about the least periods. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 4000000
attribute [local irreducible] Rule30.run

def ComesBack (x : Row) (o : Int) (p : Nat) := ∀i : Int,o≤i → frame x p i=x i

variable {x : Row} {o : Int} {p : Nat}

theorem ComesBack.times (h : ComesBack x o p) (k : Nat) : ComesBack x o (p*k) := by
  induction k with
  | zero => rw [Nat.mul_zero];intro i _;rw [Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ]
    intro i l
    rw [Ruler.add,Ruler.same ih _ i l,h i l]

theorem ComesBack.more (h : ComesBack x o p) : ComesBack x (o-1) (p*2) := by
  intro i l
  by_cases a : o≤i
  · exact h.times 2 i a
  have e : ∀j : Int,i<j → frame x p j=x j := fun j u => h j (by omega)
  by_cases b : frame x p i=x i
  · have c : ComesBack x i p := by
      intro j u
      rcases (show i=j ∨ i<j by omega) with rfl|d
      · exact b
      exact e j d
    exact c.times 2 i (by omega)
  have g := (Ruler.front (x:=frame x p) (y:=x) (j:=i) ⟨b,e⟩ p).1
  rw [←Ruler.add,←Nat.mul_two] at g
  cases v : frame x p i <;> simp [v] at b g <;> simp [b,g]

theorem ComesBack.west (h : ComesBack x o p) (d : Nat) :
    ComesBack x (o-↑d) (p*2^d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show o-↑(d+1:Nat)=o-↑d-1 by omega,Nat.pow_succ,←Nat.mul_assoc]
    exact ih.more

theorem Six.covers {up q : Bool} {b : Fin 4} (h : Six.Register x o up q b) :
    ComesBack x (o-6) 2195456 := by
  have a := Six.motion h 4
  rw [show add b (Six.amount up q*4)=b by apply Fin.ext;unfold add;simp;omega] at a
  intro i l
  unfold Ruler.frame
  by_cases e : i<o
  · let j := (o-1-i).toNat
    have z : j<6 := by unfold j;omega
    rw [show i+↑(2195456:Nat)=o+↑(548864*4:Nat)-1-↑j by unfold j;omega,
      a.1 j z,show i=o-1-↑j by unfold j;omega,h.1 j z]
  by_cases c : i<o+23
  · let j := (i-o).toNat
    have z : j<23 := by unfold j;omega
    rw [show i+↑(2195456:Nat)=o+↑(548864*4:Nat)+↑j by unfold j;omega,
      a.2.1 j z,show i=o+↑j by unfold j;omega,h.2.1 j z]
  let j := (i-(o+23)).toNat
  rw [show i+↑(2195456:Nat)=o+↑(548864*4:Nat)+↑(23:Nat)+↑j by unfold j;omega,
    a.2.2 j,show i=o+↑(23:Nat)+↑j by unfold j;omega,h.2.2 j]

end Rule30.Succinct.West.Wave.Cube.Counter
