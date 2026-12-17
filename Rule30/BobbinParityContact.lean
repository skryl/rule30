import Rule30.BobbinParityDirection

/-! Actual contacts with matching targets, and a one-cell test of the immediate Rule 30 gate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

variable (c : Clock)

theorem copied (q m k : Nat) : control c q (m+2^k) k=control c q m k := by
  have h := jump c q m k
  rw [control,control,h.2 _ (by omega),h.2 _ (by omega)]

theorem context (q : Nat) (w : Word) (l : w.length=k) (b : Bool) :
    ∃ m,m<2^(k+1) ∧ word c q m k=w ∧ digit c q m k=b ∧ control c q m k=gate c q k w := by
  let i := seek c q w k
  have h : word c q i k=w := by unfold i;rw [←l];exact found _ _ _
  have g : i<2^k := (search c q w k).1
  rw [Nat.pow_succ]
  by_cases e : digit c q i k=b
  · exact ⟨i,by omega,h,e,rfl⟩
  exact ⟨i+2^k,by omega,stable _ _ _ _ |>.trans h,
    by rw [toggle,Bool.eq_not_of_ne e,Bool.not_not],copied _ _ _ _⟩

def Fires (q m k : Nat) (b d : Bool) :=
  digit c q m k=b ∧ control c q m k=d ∧ digit c (q+1) m k=(b ^^ d)

theorem test (q m k : Nat) (h : control c q m k=false) (r : Int) (l : r=1 ∨ r=2) :
    let z := state c q m
    let i := c.tap k
    z (i+1)=false ∧ z (i+2)=false ∧
      frame (CyclicScan.Duet.change z (i+r) true) 1 i=(!digit c (q+1) m k) := by
  dsimp only
  have g := h
  rw [control,Bool.or_eq_false_iff] at g
  refine ⟨g.1,g.2,?_⟩
  rw [step,h,Bool.xor_false,digit,show (1:Nat)=0+1 by decide,HiddenTile.advance,
    Ruler.origin,CyclicScan.Duet.change.other _ _ _ (by omega)]
  rcases l with rfl|rfl
  · rw [CyclicScan.Duet.change.bit,CyclicScan.Duet.change.other _ _ _ (by omega),g.1,g.2]
    simp [localRule]
  rw [CyclicScan.Duet.change.other _ _ _ (by omega),CyclicScan.Duet.change.bit,g.1,g.2]
  simp [localRule]

theorem contrast (q : Nat) (h : mixed k (gate c q k)=true)
    (mask : Nat → Bool) (p : ∃ i<k,mask i=true) (b : Bool) :
    ∃ m n,m<2^(k+1) ∧ n<2^(k+1) ∧
      Shift mask k (word c q m k) (word c q n k) ∧
      Fires c q m k b false ∧ Fires c q n k b true := by
  obtain ⟨u,v,r,f,g⟩ := direction h p
  obtain ⟨m,i,e,l,s⟩ := context c q u r.1 b
  obtain ⟨n,j,d,t,z⟩ := context c q v r.2.1 b
  rw [f] at s
  rw [g] at z
  refine ⟨m,n,i,j,by rw [e,d];exact r,⟨l,s,?_⟩,⟨t,z,?_⟩⟩
  · rw [step,l,s]
  rw [step,t,z]

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
