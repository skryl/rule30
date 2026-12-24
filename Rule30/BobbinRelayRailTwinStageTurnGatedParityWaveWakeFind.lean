import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeScan

/-!
The selected address is computed by finite Rule 30 samples. The width bound makes the mathematical search total.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def first (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := first f n
    if f j then j else n+1

theorem search (f : Nat → Bool) (n : Nat) :
    first f n≤n ∧ (∀i<first f n,f i=false) ∧
      (f (first f n)=false → ∀i≤n,f i=false) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,fun i l => ?_,fun e i l => ?_⟩
    · rw [first] at l
      omega
    rw [show i=0 by omega]
    exact e
  | succ n ih =>
    rw [first]
    cases e : f (first f n) with
    | false =>
      have v := ih.2.2 e
      simp only [Bool.false_eq_true,↓reduceIte]
      refine ⟨Nat.le_refl _,fun i k => v i (by omega),?_⟩
      intro z i l
      by_cases g : i=n+1
      · rw [g,z]
      exact v _ (by omega)
    | true =>
      simp only [↓reduceIte]
      exact ⟨Nat.le_trans ih.1 (Nat.le_succ _),ih.2.1,fun g => by simp [e] at g⟩

def mark (x : Row) (o : Int) (T p : Nat) := first (probe x o T p) (budget p)

variable {x : Row} {o : Int} {T p : Nat}

theorem selected (h : Drifted x o T) (l : 0<p) (m : p%4=0) :
    let d := mark x o T p
    0<d ∧ d≤budget p ∧ probe x o T p d=true ∧ (∀i<d,probe x o T p i=false) := by
  let d := mark x o T p
  have b := search (probe x o T p) (budget p)
  have u : probe x o T p d=true := by
    cases y : probe x o T p d with
    | true => rfl
    | false =>
      obtain ⟨i,_,v,z⟩ := witness h l m
      rw [b.2.2 y i v] at z
      contradiction
  refine ⟨?_,b.1,u,b.2.1⟩
  change 0<d
  by_cases z : d=0
  · rw [z,probe,due,Nat.zero_mul,Nat.add_zero,changed,show ↑(0 : Nat)=(0:Int) from rfl,
        (start h p m).2 _ (Nat.le_refl _)] at u
    simp at u
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
