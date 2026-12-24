import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepFlash

/-!
The sweep terminates on every initial bank launch. The parity is the first alert and the next set digit chooses the ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The factual index m and duration w identify the selected physical
cell in the proof. The head runs until inspect reports the offset i. -/
def Visit (x : Row) (t : Nat) (z : Int) (p : Bool) (m : Nat) :=
  ∃w i,i<5 ∧ ray w+i=tap m ∧ Caught x t z p w i

variable {x : Row} {r m N i j : Nat} {p : Bool}

theorem visit (h : Contrast.Live x r) (l : 1≤m)
    (g : Contrast.Digit m r p.toNat) :
    Visit x (endAt r) (site (endAt r) (Head.front p)) p m := by
  have e := deep l
  let w := (tap m-123)/5
  let i := (tap m-123)%5
  have a : i<5 := by unfold i;omega
  have b : ray w+i=tap m := by unfold ray w i;omega
  have d := Contrast.uncoupled g l
  rw [←b] at d
  exact ⟨w,i,a,b,caught h d a⟩

theorem residue (r : Nat) : (odd r).toNat=r%2 := by
  rcases (show r%2=0 ∨ r%2=1 by omega) with e|e <;> rw [odd,e] <;> rfl

theorem rank (h : 2≤r) : ∃m,1≤m ∧ Contrast.Digit m r (odd r).toNat := by
  have a : r<2^r := Nat.lt_two_pow_self
  have g : r%2^r≠(odd r).toNat%2^r := by
    rw [Nat.mod_eq_of_lt a,residue,Nat.mod_eq_of_lt (by omega : r%2<2^r)]
    omega
  obtain ⟨m,_,d⟩ := Contrast.least g
  refine ⟨m,?_,d⟩
  by_cases e : m=0
  · subst m
    have v : r%2≠(odd r).toNat%2 := d.2
    rw [residue,Nat.mod_mod] at v
    contradiction
  omega

theorem reaches (u : i≤N) (v : j≤N) (c : Bool) :
    let x := initial N i j c
    let r := pulses N i j
    let t := endAt r
    Contrast.Starts x r c ∧
      ∃m,1≤m ∧ Contrast.Digit m r (odd r).toNat ∧
        Visit x t (cursor x t) (odd r) m := by
  have a := Contrast.starts u v c
  obtain ⟨m,l,d⟩ := rank (r:=pulses N i j) (by unfold pulses bias;omega)
  refine ⟨a,m,l,d,?_⟩
  rw [a.2.1]
  exact visit (entered u v c (Nat.le_refl _)) l d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
