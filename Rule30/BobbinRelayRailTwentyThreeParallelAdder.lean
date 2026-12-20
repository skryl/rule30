import Rule30.BobbinRelayRailTwentyThreeParallelTable

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Six generated cells of the same row feed two further ordinary
Rule 30 updates. The outputs are the sum and carry of this tile's
two operands and the common carry input. Each of the six cells
is essential on at least one input.
-/

variable {i n : Nat}

def sum (s a b : Bool) := s ^^ a ^^ b
def carry (s a b : Bool) := (s && a) || (s && b) || (a && b)

theorem wired (k : Nat) (s : Bool) (a b : Data) (h : i≤n) :
    let x := frame (install k s a b) (stamp k n+4)
    (x (lane i 206)=output 0x39 s (a i) (b i) ∧
     x (lane i 205)=output 0x0e s (a i) (b i) ∧
     x (lane i 204)=output 0xab s (a i) (b i)) ∧
    (x (lane i 112)=output 0x59 s (a i) (b i) ∧
     x (lane i 111)=output 0x80 s (a i) (b i) ∧
     x (lane i 110)=output 0x31 s (a i) (b i)) := by
  dsimp only
  have g (j : Nat) (u : j<372) := sample k s a b h u (by decide : 4≤21)
  rw [g 206 (by decide),g 205 (by decide),g 204 (by decide),
    g 112 (by decide),g 111 (by decide),g 110 (by decide)]
  clear g
  generalize a i=y
  generalize b i=z
  revert s y z;decide +kernel

theorem advance (x : Row) (t : Nat) (i j : Nat) :
    frame x (t+1) (lane i (j+2))=localRule (frame x t (lane i (j+2)))
      (frame x t (lane i (j+1))) (frame x t (lane i j)) := by
  simp only [frame,run,Rule30.step]
  rw [show lane i (j+2)+↑(t+1:Nat)-1=lane i (j+2)+↑t by unfold lane;omega,
    show lane i (j+2)+↑(t+1:Nat)+1=lane i j+↑t by unfold lane;omega,
    show lane i (j+2)+↑(t+1:Nat)=lane i (j+1)+↑t by unfold lane;omega]

theorem full_adder (k : Nat) (s : Bool) (a b : Data) (h : i≤n) :
    let x := frame (install k s a b) (stamp k n+5)
    x (lane i 206)=sum s (a i) (b i) ∧ x (lane i 112)=carry s (a i) (b i) ∧
      (x (lane i 206)).toNat+2*(x (lane i 112)).toNat=s.toNat+(a i).toNat+(b i).toNat := by
  obtain ⟨⟨u,v,w⟩,⟨d,e,f⟩⟩ := wired k s a b h
  dsimp only
  rw [show stamp k n+5=stamp k n+4+1 by omega,
    advance _ _ i 204,advance _ _ i 110,u,v,w,d,e,f]
  clear u v w d e f
  generalize a i=y
  generalize b i=z
  revert s y z;decide +kernel

def flipBit (x : Row) (p : Int) : Row := fun j => if j=p then !x j else x j

/-- At s=1, a=0, b=0 the sum has two low OR inputs.
At s=0, a=0, b=1 the carry has two low OR inputs. In either case,
changing any one predecessor changes the resulting bit. -/
theorem essential (x : Row) (i j : Nat) (u : x (lane i j)=false)
    (v : x (lane i (j+1))=false) (q : Fin 3) :
    frame (flipBit x (lane i (j+q.val))) 1 (lane i (j+2))≠frame x 1 (lane i (j+2)) := by
  rw [advance _ 0,advance _ 0,Ruler.origin,Ruler.origin,flipBit,flipBit,flipBit]
  have inj (a b : Nat) : lane i (j+a)=lane i (j+b) ↔ a=b := by unfold lane;omega
  simp only [inj,show lane i j=lane i (j+q.val) ↔ 0=q.val by unfold lane;omega,u,v]
  generalize x (lane i (j+2))=b
  revert b q;decide +kernel

theorem sum_witness (k : Nat) (a b : Data) (h : i≤n) (u : a i=false) (v : b i=false)
    (q : Fin 3) :
    let x := frame (install k true a b) (stamp k n+4)
    frame (flipBit x (lane i (204+q.val))) 1 (lane i 206)≠frame x 1 (lane i 206) := by
  obtain ⟨⟨_,z,w⟩,_⟩ := wired k true a b h
  rw [u,v] at z w
  exact essential _ i 204 w z q

theorem carry_witness (k : Nat) (a b : Data) (h : i≤n) (u : a i=false) (v : b i=true)
    (q : Fin 3) :
    let x := frame (install k false a b) (stamp k n+4)
    frame (flipBit x (lane i (110+q.val))) 1 (lane i 112)≠frame x 1 (lane i 112) := by
  obtain ⟨_,⟨_,z,w⟩⟩ := wired k false a b h
  rw [u,v] at z w
  exact essential _ i 110 w z q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
