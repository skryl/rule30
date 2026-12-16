import Rule30.ForwardLoomBraidBell110DockPin

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

/-- Start at the live contact. The one bit at −1 is the only input.
The eight receiver positions from −9 through −2 are all zero. -/
def board (d : Bool) (east : Row) : Row := fun i =>
  if i< -9 then Bell110.receive.load (carry previous (supply latch 0)) (i+9)
  else if i= -1 then d else if i<0 then false else east i

theorem starts (d : Bool) (east : Row) : Raw (board d east) d := by
  refine ⟨⟨?_,?_⟩,by simp [board]⟩
  · intro i g
    rw [view,board,if_pos (by omega),show (-9:Int)+i+9=i by omega]
  intro j g
  rw [view,board,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  change (0:Nat).testBit j=false
  simp

theorem diff (east : Row) (i : Int) : board true east i≠board false east i ↔ i= -1 := by
  by_cases h : i= -1
  · simp [h,board]
  simp [board,h]

theorem replay (d : Bool) (east : Row) (k : Nat) :
    let x := run (board d east) (69936*k)
    Read x d ∧ ∀j : Nat,j<8 → x (-9+↑j)=false := by
  have h := (starts d east).forever k
  refine ⟨h.read,?_⟩
  intro j u
  have q := h.1.2 j u
  change (0:Nat).testBit j=view (run (board d east) (69936*k)) (-9) (0+↑j) at q
  simpa [view] using q.symm

theorem halfLine (d : Bool) (east : Row) (i : Int) (l : i≤ -10-69936) :
    right (board d east) 69936 i=right (board d east) 0 (i+69936) := by
  let j := i+69936+9
  have a := (starts d east).next.1.1 j (by unfold j;omega)
  have b := (starts d east).1.1 j (by unfold j;omega)
  have z := a.trans b.symm
  rw [view,view,show (-9:Int)+j=i+69936 by unfold j;omega] at z
  rw [right,right,show i+69936+↑(0:Nat)=i+69936 by omega]
  exact z

theorem west :
    ∃a d : Nat,0<d ∧ ∀b east,∀i : Int,i≤ -10-↑a → board b east (i-d)=board b east i := by
  have g := determines (d:=69936) (by decide) (t:=69936) (s:=0) (by decide)
    (halfLine false (fun _ => false))
  obtain ⟨a,d,l,_,w⟩ := g.repeats
  refine ⟨69936+a,d,l,?_⟩
  intro b east i k
  have z := w i (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock
