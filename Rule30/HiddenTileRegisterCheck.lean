import Rule30.HiddenTileSweepPacket

/-! At the eastern edge of a lower region, the last pair of the
incoming clock is exactly 00 or 01 in increasing site order.
Its second bit is the result of the live population test. -/
namespace Rule30.HiddenTile.Register
open Ruler (frame)
open Curtain (time size port Printed pieces line entry layout shape)
open Pace Pace.Piece
open Restart (Bits)

def write (k n : Nat) := time k n-24
def stage (k n : Nat) := time k n-25
def lip (k n : Nat) : Int := -↑(write k n)
def path (k : Nat) (w : Bits) := line k w++[middle,middle]

theorem tally (k n : Nat) :
    stage k n+1=write k n ∧ write k n+24=time k n ∧ stage k n%17=9 := by
  unfold stage write time Curtain.budget
  omega

theorem dimensions (k : Nat) (w : Bits) :
    pieces k w=path k w++[middle] ∧
    entry (size w.length)-↑(width (path k w))=port k w.length+2 ∧
    ticks (path k w)+170*k=time k w.length+136+170*w.count true ∧
    offset (path k w)%17=0 ∧ ticks (path k w)%17=0 := by
  have q := (layout k w).1
  unfold path
  refine ⟨by rw [pieces,List.append_assoc];rfl,?_,?_,?_,?_⟩
  · rw [width_append,show width [middle,middle]=156 by decide]
    omega
  · rw [ticks_append,show ticks [middle,middle]=136 by decide]
    unfold line time
    rw [(shape _ _).2.1]
    omega
  · rw [offset_append,show offset [middle,middle]=0 by decide,Nat.add_zero]
    exact (shape _ _).2.2
  rw [ticks_append,show ticks [middle,middle]=136 by decide]
  unfold line
  rw [(shape _ _).2.1]
  unfold Curtain.budget
  omega

set_option maxHeartbeats 5000000 in
theorem endCheck : ∀ i : Fin seam.count, ∀ u : Fin 10,
    77+2*u.val<78+seam.width i.val ∧
    (roll (2^78*seam.value i.val+body middle 0) u.val).testBit 77=lane false u.val (-1) := by
  decide +kernel

variable {x : Row} {j : Int} {u k t : Nat} {w : Bits}

theorem lastBit (h : Hot x j [middle]) (hu : u≤9) :
    frame x u (j-1)=lane false u (-1) := by
  obtain ⟨c,i,l,p⟩ := h
  have a := join c.1 p (parts middle 0).1
  obtain ⟨g,f⟩ := endCheck ⟨i,l⟩ ⟨u,by omega⟩
  dsimp only at g f
  rw [show j-1=j-↑(span middle)+↑(77:Nat) by change _=j-↑(78:Nat)+_;omega,
    Difference.history a u _ (by change 77<78+seam.width i-2*u;omega)]
  exact f

end Rule30.HiddenTile.Register
