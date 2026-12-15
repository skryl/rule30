import Rule30.ForwardLoomForge

/-! At a fixed head, a single (inverted) raw input and a table bit
give the two literal cells of the conditional two-bit appendant. -/
namespace Rule30.ForwardLoom.Forge

def packet (x : Row) (p : Int) : List Bool :=
  if x (port p+2) then [x (port p),true] else []

def issue (a b : Bool) : List Bool := if b then [a,true] else []

theorem site (s : Line) (k : Nat) (p : Int) (d : Nat) (i : Int) (j : Nat)
    (l : i+244-↑d=↑j) (r : j<272) :
    run (row s) (period*k+d) (port p+i)=(clock (s (↑k-p)) d).testBit j := by
  rw [orbit,now,lane,
    show -((port p+i+244-↑(period*k+d:Nat))/272)=↑k-p by unfold port period;omega,
    show ((port p+i+244-↑(period*k+d:Nat))%272).toNat=j by unfold port period;omega,
    clock,clock,show (period*k+d)%17=d%17 by unfold period;omega]

variable {s : Line} {k : Nat} {p : Int} {a b : Bool}

private theorem pins : ∀ a b,
    (clock (block a b) 0).testBit 235=a ∧
    (clock (block a b) 0).testBit 241=(!b) ∧
    (clock (block a b) 7).testBit 237=b ∧
    (clock (block a b) 8).testBit 235=(a || !b) ∧
    (clock (block a b) 8).testBit 236=(!b) ∧
    (clock (block a b) 8).testBit 237=(!b) ∧
    (clock (block a b) 8).testBit 238=a ∧
    (clock (block a b) 8).testBit 239=(!a) := by decide +kernel

theorem opening (h : s (↑k-p)=block a b) :
    let x := run (row s) (period*k)
    x (port p-9)=a ∧ x (port p-3)=(!b) ∧ run x 7 (port p)=b := by
  dsimp only
  rw [←run_add]
  have q := pins a b
  have r := site s k p 0 (-9) 235 (by decide) (by decide)
  have t := site s k p 0 (-3) 241 (by decide) (by decide)
  have u := site s k p 7 0 237 (by decide) (by decide)
  rw [h] at r t u
  simp only [Int.add_zero,Nat.add_zero] at r t u
  exact ⟨r.trans q.1,t.trans q.2.1,u.trans q.2.2.1⟩

theorem contact (h : s (↑k-p)=block a b) :
    let y := run (row s) (period*k+8)
    y (port p-1)=(a || !b) ∧ y (port p)=(!b) ∧ y (port p+1)=(!b) ∧
      y (port p+2)=a ∧ y (port p+3)=(!a) := by
  have r := site s k p 8 (-1) 235 (by decide) (by decide)
  have t := site s k p 8 0 236 (by decide) (by decide)
  have u := site s k p 8 1 237 (by decide) (by decide)
  have v := site s k p 8 2 238 (by decide) (by decide)
  have w := site s k p 8 3 239 (by decide) (by decide)
  rw [h] at r t u v w
  rw [Int.add_zero] at t
  obtain ⟨i,j,l,m,n⟩ := (pins a b).2.2.2
  exact ⟨r.trans i,t.trans j,u.trans l,v.trans m,w.trans n⟩

theorem write (h : s (↑k-p)=block a b) :
    let z := run (row s) (period*k+9)
    z (port p)=(a && b) ∧ z (port p+2)=b ∧ packet z p=issue a b := by
  obtain ⟨r,t,u,v,w⟩ := contact h
  dsimp only
  rw [show period*k+9=period*k+8+1 by omega,run]
  unfold packet
  rw [step,step,r,t,u,show port p+2-1=port p+1 by omega,
    show port p+2+1=port p+3 by omega,u,v,w]
  cases a <;> cases b <;> decide

theorem suppressed (h : s (↑k-p)=4) :
    let z := run (row s) (period*k+9)
    z (port p)=false ∧ z (port p+2)=true ∧ packet z p=[false,true] := by
  dsimp only
  have a := site s k p 9 0 235 (by decide) (by decide)
  have b := site s k p 9 2 237 (by decide) (by decide)
  rw [h,Int.add_zero] at a
  rw [h] at b
  rw [packet,a,b]
  decide +kernel

end Rule30.ForwardLoom.Forge
