import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixOrder
import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixLink

/-! After the first mismatch, the selected chain
processes the entire remaining suffix. Its own timing word
selects the next higher marker. This repeats at every rank on
a single unedited trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)
open Block (Base Setup Phase period atBlock Tracks)

structure Return (x : Row) (j n s e : Nat) (p : Point) (q : Nat → Point) (k : Nat) : Prop where
  bits : Counter (signal x j q k)
  timing : Counter (control x j q k)
  each : ∀t,∃d z,Step x j p q k t d z
  again : ∀d l,∃t z,l≤t ∧ Step x j p q k t d z
  live : ∀t i,lift k i<n →
    Bridge.date x j (send (q k) t) (tap (q k) (q (lift k i))+1)<
      (send (q k) t).tick+s
  acts : ∀t i,control x j q k t i=(!signal x j q k t i) ∧
    (control x j q k t i=true ↔
      let r := send (q k) t
      let d := tap (q k) (q (lift k i))
      Bridge.date x j r (d+1)=Bridge.date x j r d+1)
  phases : ∀b r,Phase x s e b r →
    Relay x j p q k (Block.word x j p q r) ∧ Relay x j p q k (Block.waits x j p q r)
  dates : ∀b r,Phase x s e b r → ∀t d z,Step x j p q k t d z →
    ∀i,lift k i<n → Ordered x j s p q r k t i z

variable {x : Row} {j n s e : Nat} {p : Point} {q : Nat → Point}

theorem result (a : Setup x j n s e p q) (h : Seed x j) (k : Nat) :
    Return x j n s e p q k :=
  ⟨(codes a.toLevels h k).1,(codes a.toLevels h k).2,reading a.toLevels h k,returns a.toLevels h k,
    fun t _ l => ready a h l t,fun t i => ⟨active a.toLevels h k t i,controlled x j q k t i⟩,
    fun _ _ v => phase a.toBase h v k,fun _ _ v _ _ _ w _ l => ordered a h v w l⟩

theorem binary (w : List Bool) (l : Nat) :
    ∃s e p q,Scale (encode w) s ∧ 2*l<e ∧ Base (encode w) s e p q ∧
      ∀n : Nat,∃d : Nat,
        let r := send p d
        let y := fun i => send (q i) d
        let z := s*(2*d+1)
        Block.Operation (encode w) (w.length+32) n z e r y ∧
        ∀k,Return (encode w) (w.length+32) n z e r y k := by
  obtain ⟨s,e,p,q,c,v,a,u⟩ := Block.binary w l
  refine ⟨s,e,p,q,c,v,a,?_⟩
  intro n
  obtain ⟨d,b⟩ := u n
  exact ⟨d,b,result b.toSetup (East.word w)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
