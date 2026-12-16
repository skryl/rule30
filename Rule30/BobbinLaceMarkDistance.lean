import Rule30.BobbinLaceMarkCut
import Rule30.QueueVetoCrossEmpty

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! The positive head looks like an empty age throughout a
growing strip, forever in the moving frame. This compares valid
clock parses. The comparison row need not itself be an installed
member of the family. -/

open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Binary (body bits parse capacity)
open Ruler (frame)

theorem padValue (l : Nat) (w : Word) :
    body (true::(List.replicate l false++true::w))=2^(l+1)*(2*(body w+1)+1) := by
  induction l with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Queue.Binary.body,Bool.toNat_true]
    omega
  | succ l ih =>
    rw [List.replicate_succ,List.cons_append,Queue.Binary.body,Queue.Binary.body,
      Bool.toNat_false,Bool.toNat_true,Nat.pow_succ 2 (l+1),Nat.mul_right_comm _ 2]
    rw [Queue.Binary.body,Bool.toNat_true] at ih
    omega

theorem spacing (c : Queue.Fast.Clock) (j r : Nat) :
    c.tap (j+r)+↑r≤c.tap j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := c.decrease (j+r)
    rw [←Nat.add_assoc];omega

variable (u : Pairs) (k : Nat)

theorem valuation (h : same u) :
    ∃p, body ((board u k).tape (input u))=2^(20*u.length+10)*(2*p+1) := by
  change ∃p, body (line source (input u) (index u.length))=_
  let w := rest.drop 2++children (u.flatMap thirds)
  have v : margin u=List.replicate (20*u.length+9) false++true::w := by
    rw [margin,show 20*u.length+9=20*u.length+8+1 by omega,
      List.replicate_succ' (n:=20*u.length+8),List.append_assoc]
    rfl
  rw [arrived u h,v]
  exact ⟨_,padValue _ _⟩

theorem distant (h : same u) (m : Nat) (x : Row) {t : Nat}
    (a : (board u k).tick (input u)≤t) :
    let b := board u k
    let w := input u
    let c := b.clock w
    parse c m x b.index []=true →
    (∀ i>c.d, x i=c.x i) →
    Rightmost (frame b.line t) (frame x (t-b.tick w))
      (c.tap (b.index+(20*u.length+11))) := by
  intro b w c p e
  obtain ⟨n,q⟩ := valuation u k h
  have l : b.index+(20*u.length+10+1)<bits c m b.index [] := by
    have g := Queue.Binary.room (b.initialAge w) m
    rw [show w=input u from rfl,input,Fifo.load.length,(encoded u).1,capacity,Nat.zero_mul] at g
    unfold bits capacity c w input
    omega
  rw [show c=b.clock w from rfl,b.tap_eq]
  exact b.separateEmpty q l p e a

theorem aliasStrip (h : same u) (m : Nat) :
    let b := board u k
    let w := input u
    let c := b.clock w
    ∃ x, parse c m x b.index []=true ∧ (∀i>c.d,x i=c.x i) ∧
      ∀t,b.tick w≤t → ∀j,b.pin-↑(20*u.length+10:Nat)<j →
        frame b.line t j=frame x (t-b.tick w) j := by
  intro b w c
  have p := b.trialParse w m b.index []
  have z := b.trialHeader w b.index []
  refine ⟨_,p,z,?_⟩
  intro t a j l
  apply (distant u k h m _ a p z).2
  rw [show b.index+(20*u.length+11)=b.index+1+(20*u.length+10) by omega,b.tap_eq]
  have v := spacing b.baseClock (b.index+1) (20*u.length+10)
  unfold Board.pin at l
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
