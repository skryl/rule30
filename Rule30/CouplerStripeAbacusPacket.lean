import Rule30.CouplerStripeAbacusEncounter

/-! The physical collision is reduced to eight short prefix
computations. The remainder of the loaded row is unconstrained by
this reduction. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def stage (x : Row) (i j : Nat) := x (2*↑i+↑j)
def update (z : Nat) := (z <<< 1) ^^^ (z ||| (z >>> 1))
def roll (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => update (roll z t)
def packet (r : Fin 8) := 1 ||| (Counter.orbit (192+r.val) <<< 3)
def view (r : Fin 8) (t : Nat) := roll (packet r) t

structure Patch (x : Row) (i z k : Nat) : Prop where
  west : ∀j≤2*(↑i:Int),x j=stripe j
  east : ∀j≤k,stage x i j=z.testBit j

variable {x : Row} {i z k n a b : Nat}

theorem Patch.next (h : Patch x i z (k+1)) : Patch (step x) i (update z) k := by
  refine ⟨Duplex.advance h.west,?_⟩
  intro j l
  have cells := h.east
  unfold stage at cells
  rw [stage,step,update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,show 2*(↑i:Int)+↑j+1=2*↑i+↑(j+1:Nat) by omega,
    cells j (by omega),cells (j+1) (by omega),localRule]
  by_cases p : 1≤j
  · rw [decide_eq_true p,Bool.true_and,show 2*(↑i:Int)+↑j-1=2*↑i+↑(j-1:Nat) by omega,
      cells _ (by omega),Nat.add_comm 1 j]
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero,
    h.west _ (by omega),alternating.left,high]
  rfl

theorem Patch.later (h : Patch x i z k) (t : Nat) (l : t≤k) :
    Patch (run x t) i (roll z t) (k-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have g := ih (by omega)
    rw [show k-t=k-(t+1)+1 by omega] at g
    exact g.next

theorem Loaded.initial (h : Loaded x n a b) :
    Patch (run x b) (head b) (packet (octet (a+b))) 110 := by
  have f := h.arrival.1
  refine ⟨f.1,?_⟩
  intro j l
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ 3≤j by omega with rfl|rfl|rfl|u
  · rw [stage,Int.natCast_zero,Int.add_zero,f.1 _ (by omega),high]
    simp [packet,Nat.testBit_or,Nat.testBit_shiftLeft]
  · rw [stage,Int.ofNat_one,f.2.1]
    simp [packet,Nat.testBit_or,Nat.testBit_shiftLeft];decide
  · rw [stage,show (↑(2:Nat):Int)=2 by rfl,f.2.2.1]
    simp [packet,Nat.testBit_or,Nat.testBit_shiftLeft];decide
  have q := h.contact 0 (↑(j-3:Nat)) (by omega) (by have := bounds n;omega)
  rw [Nat.add_zero,Nat.add_zero,repeats _ _ _ (by omega),←Counter.read_eq,
    show port b+3-↑(0:Nat)+↑(j-3:Nat)=2*↑(head b)+↑j by unfold port;omega] at q
  rw [stage,q,Abacus.packet,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true u,
    Bool.true_and,show (1:Nat).testBit j=false by
      rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
      simp;omega]
  rfl

theorem Loaded.window (h : Loaded x n a b) (t j : Nat) (l : j+t≤110) :
    stage (run (run x b) t) (head b) j=(view (octet (a+b)) t).testBit j :=
  (h.initial.later t (by omega)).east j (by omega)

end Rule30.WriteChain.Abacus
