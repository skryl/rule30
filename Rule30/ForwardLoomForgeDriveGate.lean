import Rule30.ForwardLoomForgeDriveLight

/-! At either receiver the live digit reaches the left neighbor of
the second writer. Its center and right neighbor are low. -/
namespace Rule30.ForwardLoom.Forge.Drive

def entrance (p : Int) (f : Bool) := if f then port p-64 else port p
def tip (p : Int) (f : Bool) := entrance p f+64
def firstSite (p : Int) (f : Bool) := if f then port p-1 else port p+62
def oldSite (p : Int) (f : Bool) := tip p f-2

variable {w : Word} {i k : Nat} {p : Int}
    (q : Unmarked w) (g : w[i]?=some true) (e : ↑k-p=↑w.length+↑i)

include q g e

theorem incoming :
    let d := entrance p (odd w.length)
    let z := run (board w) (period*k+9)
    z d=false ∧ z (d+6)=true ∧ decode z d=[false,true] := by
  obtain ⟨l,h⟩ := List.getElem?_eq_some_iff.mp g
  have r := carried w k i l
  have m := q i g
  have d : address w.length k i=entrance p (odd w.length) := by
    rw [address,show (↑k-(↑w.length+↑i):Int)=p by omega]
    rcases (show w.length%2=0 ∨ w.length%2=1 by omega) with u|u <;>
      simp [offset,late,entrance,odd,m,u] <;> omega
  dsimp only at *
  rw [d,h,show slot i=false by simp [slot,m]] at r
  exact ⟨r.1,r.2.2⟩

theorem stamp :
    line w (↑k-p)=if odd w.length then 6 else 1 := by
  obtain ⟨l,h⟩ := List.getElem?_eq_some_iff.mp g
  have m := q i g
  rw [e,loaded _ _ l,h]
  rcases (show w.length%2=0 ∨ w.length%2=1 by omega) with u|u <;>
    simp [odd,load,late,slot,block,relay,u,m]

theorem contact :
    let r := tip p (odd w.length)
    let y := run (board w) (period*k+66)
    y (r-1)=true ∧ y r=false ∧ y (r+1)=false := by
  have h := stamp q g e
  have z (d : Int) (j : Nat) (a : d+178=↑j) (b : j<272) :=
    site (line w) k p 66 d j (by omega) b
  dsimp only
  rw [board,tip,entrance]
  cases f : odd w.length <;> rw [f] at h
  · simp only [Bool.false_eq_true,if_false] at h ⊢
    rw [show port p+64-1=port p+63 by omega,show port p+64+1=port p+65 by omega,
       z _ 241 (by omega) (by decide),z _ 242 (by omega) (by decide),
       z _ 243 (by omega) (by decide),h]
    decide +kernel
  simp only [if_true] at h ⊢
  rw [show port p-64+64=port p by omega]
  have u : line w (↑k-p)=relay true := h
  obtain ⟨_,v,l,r,_⟩ := arrives u
  exact ⟨v,l,r⟩

theorem token :
    run (board w) (period*k+67) (tip p (odd w.length))=true := by
  obtain ⟨u,v,l⟩ := contact q g e
  rw [show period*k+67=period*k+66+1 by omega,run,step,u,v,l]
  rfl

theorem rails :
    let z := run (board w) (period*k+67)
    z (oldSite p (odd w.length))=false ∧ z (firstSite p (odd w.length))=odd w.length := by
  have h := stamp q g e
  have z (d : Int) (j : Nat) (a : d+177=↑j) (b : j<272) :=
    site (line w) k p 67 d j (by omega) b
  dsimp only
  rw [board,oldSite,tip,entrance,firstSite]
  cases f : odd w.length <;> rw [f] at h
  · simp only [Bool.false_eq_true,if_false] at h ⊢
    rw [show port p+64-2=port p+62 by omega,
       z _ 239 (by omega) (by decide),h]
    decide +kernel
  simp only [if_true] at h ⊢
  rw [show port p-64+64-2=port p+ -2 by omega,show port p-1=port p+ -1 by omega,
       z _ 175 (by omega) (by decide),z _ 176 (by omega) (by decide),h]
  decide +kernel

end Rule30.ForwardLoom.Forge.Drive
