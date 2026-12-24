import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankRead

/-!
A finite table for the first three count digits. Every higher bit and the terminal marker are arbitrary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def visible (p h u : Bool) (v : Nat → Tape) :=
  v 16 122=p ∧ v 16 123=(p ^^ h) ∧ v 16 124=(p ^^ u) ∧
  v 17 122=(!p) ∧ v 17 123=h ∧ v 17 124=(u ^^ ((!p) && h)) ∧
  v 19 122=(!p) ∧ v 19 123=(!h) ∧ v 19 124=(u ^^ (p && (!h)))

def preview (i d : Nat) := Repeat.manyBits (List.replicate (28+d) cold) (word i)

theorem octet :
    ∀i : Fin 8,visible (odd i.val) (odd (i.val/2)) (odd (i.val/4))
      (fun d => (preview i.val d).testBit) := by
  unfold visible
  decide +kernel

theorem coldTrace (x : Tape) (n : Nat) :
    steps x n=fillTrace (List.replicate n cold) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,List.replicate_succ,fillTrace,ih]
    generalize fillTrace (List.replicate n cold) x=y
    funext i
    match i with
    | 0 => rw [fill,push];cases y 0 <;> rfl
    | 1 => rw [fill,push];cases y 0 <;> rfl
    | i+2 => rfl

theorem narrow (r : Nat) (q : Nat) (l : q<126) : cycle (r%8) q=cycle r q := by
  have g : q<tap 3 := by rw [three];exact l
  have h (i n : Nat) : cycle (i+8*n) q=cycle i q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ((pair 3 (i+8*n)).same _ g).trans ih
  have f := h (r%8) (r/8)
  rw [Nat.mod_add_div] at f
  exact f.symm

theorem closeup (r d q : Nat) (l : q<126) :
    steps (cycle r) (28+d) q=(preview (r%8) d).testBit q := by
  have h : ∀i<126,cycle r i=(word (r%8)).testBit i :=
    fun i e => (narrow r i e).symm.trans (actual (r%8) i (by omega))
  rw [coldTrace,fillLocalMany h _ _ l,Repeat.many_ok,preview]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
