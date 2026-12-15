import Rule30.DoubleWidePrefix

/-!
All 256 possible thirty-ray controller words are checked here.
The two low bits can be arbitrary. The finite table uses ticks
34 through 5, including the two samples where the extra rays
meet the origin.
-/
namespace Rule30.Double.Wide
open Rotor.Front.Pair.Compass.Four (sweep)

def early (w j : Nat) :=
  if j<30 then (sweep 1 w (34-j)).testBit j else false

private def valid (w j : Nat) :=
  (sweep 1 w (34-j) >>> j)%512≠167 ∧ Pulse.decode (fun i => early w (j+i))=0

private instance (w j : Nat) : Decidable (valid w j) := by
  unfold valid
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem lower : ∀ a : Fin 16, ∀ p q : Bool, ∀ d : Fin 4, ∀ j : Fin 2,
    valid (4*(Port.mk a p q).code+d.val) j.val := by
  decide +kernel

private def high (u : Port) (j : Nat) :=
  if j<28 then (sweep 1 u.code (32-j)).testBit j else false

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem upper : ∀ a : Fin 16, ∀ p q : Bool, ∀ j : Fin 28,
    (sweep 1 (Port.mk a p q).code (32-j.val) >>> j.val)%512≠167 ∧
    Pulse.decode (fun i => high ⟨a,p,q⟩ (j.val+i))=0 := by
  decide +kernel

private theorem remove (u : Port) (d : Fin 4) (n : Nat) :
    sweep 1 (4*u.code+d.val) n >>> 2=sweep 1 u.code n := by
  rw [← power_sweep,power_shift,Nat.shiftRight_eq_div_pow,
    show (4*u.code+d.val)/2^2=u.code by omega,power_sweep]

private theorem early_add (u : Port) (d : Fin 4) (j : Nat) :
    early (4*u.code+d.val) (2+j)=high u j := by
  by_cases l : j<28
  · rw [early,high,if_pos l,if_pos (by omega),show 34-(2+j)=32-j by omega,
      ← Nat.testBit_shiftRight,remove]
  rw [early,high,if_neg l,if_neg (by omega)]

private theorem table (u : Port) (d : Fin 4) (j : Fin 30) :
    valid (4*u.code+d.val) j.val := by
  by_cases l : j.val<2
  · exact lower u.a u.p u.q d ⟨j.val,l⟩
  obtain ⟨k,e⟩ : ∃ k : Fin 28, j.val=2+k.val := ⟨⟨j.val-2,by omega⟩,by simp;omega⟩
  have a := upper u.a u.p u.q k
  constructor
  · rw [e,Nat.shiftRight_add,remove,show 34-(2+k.val)=32-k.val by omega]
    exact a.1
  rw [e]
  simp only [Nat.add_assoc,early_add]
  exact a.2

theorem early_clear (u : Port) (d : Fin 4) (j : Fin 30) :
    (sweep 1 (4*u.code+d.val) (34-j.val) >>> j.val)%512≠167 :=
  (table u d j).1

theorem early_decode (u : Port) (d : Fin 4) (j : Fin 30) :
    Pulse.decode (fun i => early (4*u.code+d.val) (j.val+i))=0 :=
  (table u d j).2

end Rule30.Double.Wide
