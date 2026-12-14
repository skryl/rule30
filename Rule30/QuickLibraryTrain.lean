import Rule30.Simulation

/-!
A word is read along rays moving one site right at every tick. A common
48-bit start to every block makes the first 15 ticks of one block
independent of its two neighbors. If the block itself is recovered,
every concatenation, even a doubly infinite one, returns together.
-/
namespace Rule30.Quick.Seven.Library.Train

def sweep (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => let y := sweep x t; y ^^^ ((y >>> 1) ||| (y >>> 2))

theorem evolve (z : Row) (s : Int) (w u : Nat)
    (h : ∀ j : Nat, j<w → z (s+↑j)=u.testBit j) (t j : Nat) (l : j+2*t<w) :
    run z t (s+↑j+↑t)=(sweep u t).testBit j := by
  induction t generalizing j with
  | zero => simpa [run,sweep] using h j (by omega)
  | succ t ih =>
    rw [run,step,
      show s+↑j+↑(t+1:Nat)-1=s+↑j+↑t by omega,
      show s+↑j+↑(t+1:Nat)+1=s+↑(j+2:Nat)+↑t by omega,
      show s+↑j+↑(t+1:Nat)=s+↑(j+1:Nat)+↑t by omega,
      ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
    simp only [localRule,sweep,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.add_comm 1 j,Nat.add_comm 2 j]

def extend (w seam word : Nat) := word ||| (seam <<< w)

structure Belt (α : Type) where
  width : Nat
  enough : 48≤width
  tile : α → Nat
  seam : Nat
  bound : ∀ a, tile a<2^width
  common : ∀ a, tile a%2^48=seam
  renew : ∀ a, sweep (extend width seam (tile a)) 15 % 2^width=tile a

namespace Belt
variable {α : Type}

def image (b : Belt α) (a : α) := sweep (extend b.width b.seam (b.tile a))

def Shows (b : Belt α) (p : Int → α) (z : Row) (s : Int) :=
  ∀ (i : Int) (j : Nat), j<b.width → z (s-↑b.width*i+↑j)=(b.tile (p i)).testBit j

variable {b : Belt α} {p : Int → α} {z : Row} {s : Int}

theorem Shows.border (h : b.Shows p z s) (i : Int) (j : Nat) (l : j<b.width+48) :
    z (s-↑b.width*i+↑j)=(extend b.width b.seam (b.tile (p i))).testBit j := by
  rw [extend,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases a : j<b.width
  · simp [h i j a,show ¬b.width≤j by omega]
  have y := h (i-1) (j-b.width) (by have := b.enough;omega)
  rw [Int.mul_sub,Int.mul_one,show s-(↑b.width*i-↑b.width)+↑(j-b.width:Nat)=s-↑b.width*i+↑j by omega] at y
  have e := congrArg (fun u : Nat => u.testBit (j-b.width)) (b.common (p (i-1)))
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (show j-b.width<48 by omega),Bool.true_and] at e
  rw [y,e,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (b.bound _)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b.width≤j)))]
  simp [show b.width≤j by omega]

theorem Shows.read (h : b.Shows p z s) (i : Int) (t j : Nat)
    (l : j+2*t<b.width+48) :
    run z t (s-↑b.width*i+↑j+↑t)=(b.image (p i) t).testBit j :=
  evolve z _ _ _ (h.border i) t j l

theorem Shows.step (h : b.Shows p z s) : b.Shows p (run z 15) (s+15) := by
  intro i j l
  have a := h.read i 15 j (by omega)
  have e := congrArg (fun x : Nat => x.testBit j) (b.renew (p i))
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at e
  rw [show s+15-↑b.width*i+↑j=s-↑b.width*i+↑j+↑(15:Nat) by omega,a]
  exact e

theorem Shows.repeated (h : b.Shows p z s) (k : Nat) :
    b.Shows p (run z (15*k)) (s+↑(15*k:Nat)) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,run,Int.ofNat_zero,Int.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
    exact ih.step

theorem Shows.ray (h : b.Shows p z s) (i : Int) (t j : Nat) (l : j<b.width+20) :
    run z t (s-↑b.width*i+↑j+↑t)=(b.image (p i) (t%15)).testBit j := by
  have a := (h.repeated (t/15)).read i (t%15) j (by omega)
  rw [←run_add,show 15*(t/15)+t%15=t by omega,
    show s+↑(15*(t/15):Nat)-↑b.width*i+↑j+↑(t%15:Nat)=s-↑b.width*i+↑j+↑t by omega] at a
  exact a

end Belt
end Rule30.Quick.Seven.Library.Train
