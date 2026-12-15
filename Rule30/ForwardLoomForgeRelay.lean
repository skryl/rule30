import Rule30.ForwardLoomForgePins

/-! The odd-length second phase has its own port, 64 sites west
of the first one. The high digit of the pair reaches the central
station 58 ticks after writing. -/
namespace Rule30.ForwardLoom.Forge

set_option exponentiation.threshold 512

variable {s : Line} {k : Nat} {p : Int} {b : Bool}

private theorem pins : ∀b,
    (clock (relay b) 0).testBit 171=false ∧
    (clock (relay b) 0).testBit 177=(!b) ∧
    (clock (relay b) 7).testBit 173=b ∧
    (clock (relay b) 9).testBit 171=false ∧
    (clock (relay b) 9).testBit 173=b ∧
    (clock (relay b) 9).testBit 177=b ∧
    (clock (relay b) 17).testBit 177=(!b) ∧
    (clock (relay b) 66).testBit 177=b ∧
    (clock (relay b) 66).testBit 178=false ∧
    (clock (relay b) 66).testBit 179=false ∧
    (clock (relay b) 67).testBit 176=true := by decide

def decode (x : Row) (q : Int) : List Bool :=
  if x (q+6) then [x q,true] else []

theorem enter (h : s (↑k-p)=relay b) :
    let x := run (row s) (period*k)
    x (port p-73)=false ∧ x (port p-67)=(!b) ∧ run x 7 (port p-64)=b := by
  have r := site s k p 0 (-73) 171 (by decide) (by decide)
  have u := site s k p 0 (-67) 177 (by decide) (by decide)
  have v := site s k p 7 (-64) 173 (by decide) (by decide)
  rw [h] at r u v
  obtain ⟨i,j,m,_⟩ := pins b
  dsimp only
  rw [←run_add]
  exact ⟨r.trans i,u.trans j,v.trans m⟩

theorem copy {a : Bool} (h : s (↑k-p)=block a b) :
    let x := run (row s) (period*k+9)
    x (port p+6)=b ∧ decode x (port p)=issue a b := by
  have r := site s k p 9 6 241 (by decide) (by decide)
  rw [h] at r
  have e : ∀a b,(clock (block a b) 9).testBit 241=b := by decide
  rw [e] at r
  dsimp only
  rw [decode,r,(write h).1]
  cases b <;> simp [issue]

theorem send (h : s (↑k-p)=relay b) :
    let x := run (row s) (period*k+9)
    x (port p-64)=false ∧ x (port p-62)=b ∧ x (port p-58)=b ∧
      decode x (port p-64)=issue false b := by
  have r := site s k p 9 (-64) 171 (by decide) (by decide)
  have u := site s k p 9 (-62) 173 (by decide) (by decide)
  have v := site s k p 9 (-58) 177 (by decide) (by decide)
  rw [h] at r u v
  obtain ⟨i,j,m,_⟩ := (pins b).2.2.2
  refine ⟨r.trans i,u.trans j,v.trans m,?_⟩
  rw [decode,show port p-64+6=port p+ -58 by omega,show port p-64=port p+ -64 by omega,v.trans m,r.trans i]
  rfl

theorem arrives (h : s (↑k-p)=relay b) :
    let x := run (row s) (period*k+17)
    let y := run (row s) (period*k+66)
    let z := run (row s) (period*k+67)
    x (port p-50)=(!b) ∧ y (port p-1)=b ∧ y (port p)=false ∧ y (port p+1)=false ∧
      z (port p-1)=true ∧ z (port p)=b := by
  have r := site s k p 17 (-50) 177 (by decide) (by decide)
  have u := site s k p 66 (-1) 177 (by decide) (by decide)
  have v := site s k p 66 0 178 (by decide) (by decide)
  have w := site s k p 66 1 179 (by decide) (by decide)
  have l := site s k p 67 (-1) 176 (by decide) (by decide)
  rw [h] at r u v w l
  rw [Int.add_zero] at v
  obtain ⟨i,j,m,n,o⟩ := (pins b).2.2.2.2.2.2
  refine ⟨r.trans i,u.trans j,v.trans m,w.trans n,l.trans o,?_⟩
  rw [show period*k+67=period*k+66+1 by omega,run,step,show port p-1=port p+ -1 by omega,u.trans j,v.trans m,w.trans n]
  simp [localRule]

end Rule30.ForwardLoom.Forge
