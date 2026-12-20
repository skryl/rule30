import Rule30.BobbinRelayRailTwentyThreeParallelAdder

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The array reuses its own sum and carry two ordinary ticks later.
Intermediate outputs are raw sites on one orbit. Single-bit tests
in diagnostic copies witness the data dependence.
-/

variable {i n : Nat}

def unequal (s a b : Bool) := (s ^^ a) || (a ^^ b)
def nand (s a b : Bool) := !(s && a && b)

theorem operands (k : Nat) (s : Bool) (a b : Data) (h : i≤n) :
    let x := frame (install k s a b) (stamp k n+15)
    x (lane i 44)=output 0x71 s (a i) (b i) ∧
    x (lane i 45)=(a i && b i) ∧ x (lane i 46)=carry s (a i) (b i) ∧
    x (lane i 47)=sum s (a i) (b i) ∧ x (lane i 48)=(s || a i || b i) := by
  dsimp only
  have g (j : Nat) (u : j<372) := sample k s a b h u (by decide : 15≤21)
  rw [g 44 (by decide),g 45 (by decide),g 46 (by decide),
    g 47 (by decide),g 48 (by decide)]
  clear g
  generalize a i=y
  generalize b i=z
  revert s y z;decide +kernel

theorem compare (k : Nat) (s : Bool) (a b : Data) (h : i≤n) :
    let x := frame (install k s a b) (stamp k n+16)
    x (lane i 46)=(!(a i || b i)) ∧ x (lane i 47)=unequal s (a i) (b i) ∧
      x (lane i 48)=false := by
  obtain ⟨v,w,d,e,f⟩ := operands k s a b h
  dsimp only
  rw [show stamp k n+16=stamp k n+15+1 by omega,advance _ _ i 44,
    advance _ _ i 45,advance _ _ i 46,v,w,d,e,f]
  clear v w d e f
  generalize a i=y
  generalize b i=z
  revert s y z;decide +kernel

theorem reuse (k : Nat) (s : Bool) (a b : Data) (h : i≤n) :
    frame (install k s a b) (stamp k n+17) (lane i 48)=nand s (a i) (b i) := by
  obtain ⟨d,e,f⟩ := compare k s a b h
  rw [show stamp k n+17=stamp k n+16+1 by omega,advance _ _ i 46,d,e,f]
  clear d e f
  generalize a i=y
  generalize b i=z
  revert s y z;decide +kernel

private theorem altered (x : Row) (u : x (lane i 44)=true) (v : x (lane i 45)=false)
    (w : x (lane i 46)=true) (d : x (lane i 47)=false) (e : x (lane i 48)=true)
    (q : Fin 2) :
    let y := flipBit x (lane i (46+q.val))
    frame y 1 (lane i 47)≠frame x 1 (lane i 47) ∧
    frame y 2 (lane i 48)≠frame x 2 (lane i 48) := by
  dsimp only
  rw [advance _ 1 i 46,advance _ 1 i 46,advance _ 0 i 44,advance _ 0 i 44,
      advance _ 0 i 45,advance _ 0 i 45,advance _ 0 i 46,advance _ 0 i 46,
      Ruler.origin,Ruler.origin]
  have eq (a b : Nat) : lane i a=lane i b ↔ a=b := by unfold lane;omega
  simp only [flipBit,eq,u,v,w,d,e]
  revert q;decide +kernel

theorem witness (k : Nat) (a b : Data) (h : i≤n) (l : a i=false) (r : b i=true)
    (q : Fin 2) :
    let x := frame (install k true a b) (stamp k n+15)
    let y := flipBit x (lane i (46+q.val))
    frame y 1 (lane i 47)≠frame x 1 (lane i 47) ∧
    frame y 2 (lane i 48)≠frame x 2 (lane i 48) := by
  obtain ⟨u,v,w,d,e⟩ := operands k true a b h
  rw [l,r] at u v w d e
  exact altered _ u v w d e q

theorem intermediate (k : Nat) (a b : Data) (h : i≤n) (r : b i=true) :
    let x := frame (install k true a b) (stamp k n+16)
    frame (flipBit x (lane i 47)) 1 (lane i 48)≠frame x 1 (lane i 48) := by
  obtain ⟨u,_,w⟩ := compare k true a b h
  rw [r,Bool.or_true] at u
  dsimp only
  rw [advance _ 0 i 46,advance _ 0 i 46,Ruler.origin,Ruler.origin]
  simp only [flipBit,if_pos rfl,if_neg (by unfold lane;omega : lane i 48≠lane i 47),
    if_neg (by unfold lane;omega : lane i 46≠lane i 47),u,w]
  generalize frame _ _ (lane i 47)=b'
  revert b';decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
