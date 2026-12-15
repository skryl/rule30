import Rule30.WatchScan
import Rule30.WatchEncoding

/-!
A pair of independently coded operands and a programmable gap.
A silent four-tick pass precedes the reset when b is zero and
follows the write when b is one. The second NAND writes a. Thus
the test reads a XOR b at a fixed time. A miss restores the full
register invariant with value zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Xor

open Watched (alarm Locked word)
open Watched.Control (First Gap hold loop input probe)
open Watched.Control.Store (Held packet apply_instruction report stored)

structure Pair where
  a : Bool
  b : Bool
  pad : Nat
  deriving DecidableEq, Repr

def pre (x : Pair) := 25*x.pad-76+(!x.b).toNat
def gate (x : Pair) (cs : List Nat) :=
  hold (pre x) (packet (.nand false)++(packet (.nand (!x.a))++
    hold x.b.toNat (packet .test++cs)))

def meet (x : Pair) := 4*pre x+200

private theorem arithmetic (x : Pair) (u : 4≤x.pad) :
    meet x+4*x.b.toNat=100*(x.pad-1) := by
  unfold meet pre
  cases e : x.b <;> simp <;> omega

private theorem site (cs : List Nat) (w : Nat) (b : Bool) :
    input (hold b.toNat (packet .test++cs)) w (-1)=b := by
  rw [Watched.Control.input,Watched.Control.launch,
    show (-1:Int)= -↑(1:Nat) by decide,Watched.Control.left]
  cases b
  · change Watched.Control.tape ([false,false]++_) 1=false
    rw [Watched.Control.Store.fixed_bits _ _ _ (by decide)]
    decide +kernel
  change Watched.Control.tape ([false,true]++_) 1=true
  rw [Watched.Control.Store.fixed_bits _ _ _ (by decide)]
  decide +kernel

variable {w : Nat}

/-- The actual two operands are at -1 and 2 at the same tick. -/
theorem loaded (x : Pair) (cs : List Nat) (h : Locked w) :
    ∃ z, Held z x.a ∧ Gap (input (gate x cs) w) (meet x)
      (input (hold x.b.toNat (packet .test++cs)) z) := by
  let tail := hold x.b.toNat (packet .test++cs)
  let rest := packet (.nand (!x.a))++tail
  let w' := word w (pre x)
  have t := loop (packet (.nand false)++rest) (h.live (pre x))
  have live : Held w' (w'.testBit 0) := ⟨h.forever _,rfl⟩
  obtain ⟨u,g⟩ := apply_instruction (.nand false) rest live rfl
  simp [Watched.Control.Store.write] at u
  obtain ⟨v,r⟩ := apply_instruction (.nand (!x.a)) tail u rfl
  simp [Watched.Control.Store.write] at v
  rw [meet,show 4*pre x+200=4*pre x+100+100 by omega]
  exact ⟨_,v,(t.trans g).trans r⟩

theorem together (x : Pair) (cs : List Nat) (h : Locked w) :
    let z := run (input (gate x cs) w) (meet x)
    z (-1)=x.b ∧ z 2=x.a := by
  obtain ⟨_,u,g⟩ := loaded x cs h
  dsimp only
  rw [g.eq,site,stored _ u]
  exact ⟨rfl,rfl⟩

private theorem finish (b : Bool) (cs : List Nat) {a : Bool} (h : Held w a) :
    ∃ z, Held z (a ^^ b) ∧ Gap (input (hold b.toNat cs) w) (4*b.toNat) (input cs z) := by
  cases b
  · rw [Bool.xor_false]
    exact ⟨w,h,Gap.refl _⟩
  rw [Bool.xor_true]
  exact ⟨_,h.invert 0,loop cs (h.lock.live 1)⟩

theorem evaluated (x : Pair) (cs : List Nat) (h : Locked w) (u : 4≤x.pad) :
    ∃ z, Held z (x.a ^^ x.b) ∧ Gap (input (gate x cs) w) (100*(x.pad-1))
      (input (packet .test++cs) z) := by
  obtain ⟨_,p,r⟩ := loaded x cs h
  obtain ⟨_,q,s⟩ := finish x.b (packet .test++cs) p
  rw [←arithmetic x u]
  exact ⟨_,q,r.trans s⟩

theorem pass (x : Pair) (cs : List Nat) (h : Locked w) (u : 4≤x.pad) (e : x.a=x.b) :
    ∃ z, Held z false ∧ Gap (input (gate x cs) w) (100*x.pad) (input cs z) := by
  obtain ⟨_,p,r⟩ := evaluated x cs h u
  rw [e,Bool.xor_self] at p
  obtain ⟨q,s⟩ := apply_instruction .test cs p rfl
  rw [show 100*x.pad=100*(x.pad-1)+100 by omega]
  exact ⟨_,q,r.trans s⟩

theorem fire (x : Pair) (cs : List Nat) (h : Locked w) (u : 4≤x.pad) (e : x.a≠x.b) :
    First (input (gate x cs) w) (100*(x.pad-1)+1) := by
  obtain ⟨_,p,r⟩ := evaluated x cs h u
  have b : (x.a ^^ x.b)=true := by
    cases x with
    | mk a b k => cases a <;> cases b <;> simp_all
  rw [b] at p
  exact r.completes (n:=1) (report .test cs p rfl)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Xor
