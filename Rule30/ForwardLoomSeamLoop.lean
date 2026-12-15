import Rule30.ForwardLoomSeamVeto

/-! The active high digit in each ten-tick terminal return is
needed for the next 0001. Its one-cell removal yields 0010
at the next return. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def flip (x : Row) : Row := fun i => if i=3 then !x 3 else x i
def lost := [false,false,true,false]

theorem swapped (x : Nat) : flip (launch [] x)=launch [] (x ^^^ 4) := by
  funext i
  by_cases e : i≤0
  · rw [flip,if_neg (by omega),launch,launch,build,build,if_pos e,if_pos e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [flip,launch,launch,Watched.Control.right,Watched.Control.right,
    Nat.testBit_xor,show 4=2^2 by decide,Nat.testBit_two_pow]
  split
  · rw [show j=2 by omega]
    rw [show (3:Int)=1+↑(2:Nat) by decide,Watched.Control.right]
    simp
  simp [show 2≠j by omega]

private theorem changed : ∀v∈A,
    let u := v ^^^ 4
    let y := act 5 u
    u.testBit 0=false ∧ y.testBit 0=false ∧ act 3 y%8=2 := by decide +kernel

theorem invert_loop {x : Nat} (h : Stable x) :
    let z := flip (launch [] x)
    Gap z 10 (run z 10) ∧ returned (run z 10)=lost := by
  dsimp only
  let y := x ^^^ 4
  let v := x%8192 ^^^ 4
  have e : Match y v 13 := by
    intro i l
    rw [Nat.testBit_xor,Nat.testBit_xor,initial x 13 i l]
  have m := act_match (n:=7) 5 e
  have z := act_match (n:=3) 3 m
  obtain ⟨a,b,c⟩ := changed _ h
  have j : y.testBit 0=false := (e _ (by decide)).trans a
  have k : (act 5 y).testBit 0=false := (m _ (by decide)).trans b
  have g : Gap (launch [] y) 10 (launch [] (act 3 (act 5 y))) :=
    (jump [] _ j).trans (jump [3] _ k)
  have d : Match (act 3 (act 5 y)) 2 3 := by
    intro i l
    rw [z i l,initial (act 3 (act 5 v)) 3 i l]
    have u : act 3 (act 5 v)%2^3=2 := c
    rw [u]
  rw [swapped]
  change Gap (launch [] y) 10 (run (launch [] y) 10) ∧ returned (run (launch [] y) 10)=lost
  rw [g.eq]
  refine ⟨g,?_⟩
  change [false,(act 3 (act 5 y)).testBit 0,(act 3 (act 5 y)).testBit 1,
    (act 3 (act 5 y)).testBit 2]=lost
  rw [d 0 (by decide),d 1 (by decide),d 2 (by decide)];rfl

theorem controls {w : Word} (h : first false w=none) (m : Nat) :
    let z := run (seed w) (total w+10*m)
    returned z=loop ∧ returned (run z 10)=loop ∧
    returned (run (flip z) 10)=lost ∧ Gap (flip z) 10 (run (flip z) 10) := by
  dsimp only
  obtain ⟨x,u,v⟩ := state_at h m
  rw [v.eq]
  obtain ⟨g,a⟩ := cycle u
  have b := invert_loop u
  exact ⟨payload u,by rw [g.eq];exact payload a,b.2,b.1⟩

end Rule30.ForwardLoom.Seam
