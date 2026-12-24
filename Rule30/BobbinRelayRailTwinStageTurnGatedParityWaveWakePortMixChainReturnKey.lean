import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnSeat

/-!
A compatible landing phase exists within one half-period of each reference tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {T U p : Nat}

theorem found (g : Toggle x o d T p) (h : T≤U) :
    ∃k<p,Key x o d (U+k) := by
  have q := (g U h).1
  rw [Write.fold g h] at q
  have a : Write.parity (fun k => Write.control x o d (U+k)) p=true := by
    cases e : Write.parity (fun k => Write.control x o d (U+k)) p with
    | true => rfl
    | false =>
      rw [e,Bool.false_xor] at q
      cases b : rail x o U d <;> simp [b] at q
  obtain ⟨k,l,b⟩ := Write.nonempty a
  have c := (g (U+k) (by omega)).2
  have e := (g (U+k+1) (by omega)).2
  have v : rail x o (U+k) (d-2)=true := b
  have w := tick x o (U+k) (d-3)
  rw [show d-3+2=d-1 by omega,show d-3+1=d-2 by omega,v,e,Bool.true_or,
    Bool.xor_true] at w
  refine ⟨k,l,?_,v,c⟩
  simpa only [Bool.not_not,Bool.not_false] using congrArg Bool.not w.symm

def Landing (x : Row) (o : Int) (T n U : Nat) :=
  since x o T (n+1)≤U ∧ U<since x o T (n+1)+period n ∧ Key x o (address x o T n) U

theorem landing (h : Drifted x o T) (n : Nat) :
    ∃U,Landing x o T n U := by
  have l := ready (x:=x) (o:=o) (T:=T) (n:=n+1) (t:=since x o T (n+1))
    (Nat.le_refl _) n (Nat.lt_succ_self _)
  obtain ⟨k,v,w⟩ := found (taps h n).2.2.2 l
  exact ⟨_,Nat.le_add_right _ _,Nat.add_lt_add_left v _,w⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
