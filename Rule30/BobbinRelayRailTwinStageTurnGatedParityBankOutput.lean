import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankOctet

/-!
A physical write selected by the two low digits of the modified count, after every possible repair. A third digit is conditionally complemented.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {N i j n k : Nat} {p h u : Bool} {x : Row} {t : Nat}

theorem exposed (a : i≤N) (b : j≤N) (c : Bool) (e : pulses N i j%8=k%8) :
    visible (odd k) (odd (k/2)) (odd (k/4))
      (fun d => layer (initial N i j c) (endAt (pulses N i j)+d)) := by
  let r := pulses N i j
  have v (d q : Nat) (f : d≤19) (g : 122≤q) (l : q<126) :
      layer (initial N i j c) (endAt r+d) q=(preview (k%8) d).testBit q := by
    rw [endAt,Nat.add_assoc,cone _ _ _ _ (by omega),
      entered a b c (r:=r) (Nat.le_refl _),closeup r d q l,show r%8=k%8 from e]
  have y := octet ⟨k%8,by omega⟩
  dsimp only at y
  rw [show odd (k%8)=odd k by unfold odd;apply decide_eq_decide.mpr;omega,
    show odd (k%8/2)=odd (k/2) by unfold odd;apply decide_eq_decide.mpr;omega,
    show odd (k%8/4)=odd (k/4) by unfold odd;apply decide_eq_decide.mpr;omega] at y
  unfold visible
  dsimp only
  rw [v 16 122 (by decide) (by decide) (by decide),
      v 16 123 (by decide) (by decide) (by decide),v 16 124 (by decide) (by decide) (by decide),
      v 17 122 (by decide) (by decide) (by decide),v 17 123 (by decide) (by decide) (by decide),
      v 17 124 (by decide) (by decide) (by decide),v 19 122 (by decide) (by decide) (by decide),
      v 19 123 (by decide) (by decide) (by decide),v 19 124 (by decide) (by decide) (by decide)]
  exact y

theorem command (e : visible p h u (fun d => layer x (t+d))) :
    layer x (t+18) 124=(layer x (t+17) 124 ^^ (h || (!p))) := by
  dsimp only [visible] at e
  have v := update x (t+17) 122
  rw [show 122+2=124 from rfl,show 122+1=123 from rfl,e.2.2.2.2.1,e.2.2.2.1] at v
  exact v

theorem rule (k : Nat) : (odd (k/2) || (!odd k))=decide (k%4≠1) := by
  unfold odd
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with e|e|e|e <;>
    rw [e] <;> first
    | rw [show k/2%2=0 by omega,show k%2=0 by omega];rfl
    | rw [show k/2%2=0 by omega,show k%2=1 by omega];rfl
    | rw [show k/2%2=1 by omega,show k%2=0 by omega];rfl
    | rw [show k/2%2=1 by omega,show k%2=1 by omega];rfl

theorem physical (a : i<2^n) (b : j<2^n) (l : 3≤n) (c : Bool) (e : Rear.cost j≤i) :
    let k := i-Rear.cost j
    let N := extent n
    let x := initial N i j c
    let t := endAt (pulses N i j)
    visible (odd k) (odd (k/2)) (odd (k/4)) (fun d => layer x (t+d)) ∧
      layer x (t+18) 124=(layer x (t+17) 124 ^^ decide (k%4≠1)) := by
  have v : 8 ∣ bias (extent n)+62 :=
    Nat.dvd_trans (Nat.pow_dvd_pow (2:Nat) l) (aligned n)
  have d : pulses (extent n) i j%8=(i-Rear.cost j)%8 := by
    have f : pulses (extent n) i j=bias (extent n)+62+(i-Rear.cost j) := by
      unfold pulses
      cases j <;> simp [credit,Rear.cost] at e ⊢ <;> omega
    rw [f,Nat.add_mod,Nat.mod_eq_zero_of_dvd v,Nat.zero_add,Nat.mod_mod]
  have y := exposed (legal a) (legal b) c d
  exact ⟨y,by rw [←rule];exact command y⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
