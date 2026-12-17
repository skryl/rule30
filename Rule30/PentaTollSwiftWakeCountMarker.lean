import Rule30.PentaTollSwiftWakeCountZero

/-!
Four stationary copies of the same detector. The word 1101110
reaches each one exactly once through the last of the four turns.
The sensors are always active and have no memory of the date.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192

def port (k : Nat) : Int := -20-5*↑k

theorem slow (b c : Bool) {t : Nat} (l : 610≤t) (m : Nat) :
    Agree 90 (ray (input b c) (t+5*m)) (ray (input b c) t) := by
  have one (v : Nat) (a : 610≤v) :
      Agree 90 (ray (input b c) (v+5)) (ray (input b c) v) := by
    have check : ∀ b c : Bool,clip b c 615 90=clip b c 610 90 := by decide +kernel
    have w := (prefixEq b c 5 90 (by decide) (by decide) (by decide) (check b c)).after (v-610)
    rw [←Carrier.add,←Carrier.add,show 610+5+(v-610)=v+5 by omega,Nat.add_sub_of_le a] at w
    exact w
  induction m with
  | zero => intro i _;simp
  | succ m ih =>
    intro i u
    rw [Nat.mul_succ,←Nat.add_assoc,one _ (by omega) _ u,ih i u]

theorem head (n k t : Nat) (b c : Bool) (u : k<4) (a : t≤hit n k) :
    tag (ray (input b c) t) (port k+↑t-↑(offset n))=110 ↔ t=hit n k := by
  by_cases d : 610≤t
  · let v := t+5*(3-k)
    have e : v≤date n := by unfold v date hit first at *;omega
    have g : tag (ray (input b c) v) (↑v-↑(offset n)-35)=
        tag (ray (input b c) t) (port k+↑t-↑(offset n)) := by
      apply same
      intro r
      rw [slow b c d (3-k) _ (by unfold v date offset at *;omega),
        show ↑v-↑(offset n)-35+↑r.val=port k+↑t-↑(offset n)+↑r.val by unfold v port;omega]
    rw [←g]
    have eq : v=date n ↔ t=hit n k := by unfold v date hit first;omega
    by_cases z : v=date n
    · rw [z];exact iff_of_true (marker n b c).2.1 (eq.mp z)
    exact iff_of_false ((marker n b c).1 v (by omega)).1 (fun bad => z (eq.mpr bad))
  exact iff_of_false (before b c t _ (by unfold offset port;omega)).1
    (by unfold hit first;omega)

def nextMark (b c : Bool) (k d : Nat) :=
  tag (atRay b c (610+(138+5*k+d)%20)) (80+↑d)

theorem later (n k t : Nat) (b c : Bool) (u : k<4) (a : hit n k<t) (e : t≤date n) :
    tag (ray (input b c) t) (port k+↑t-↑(offset n))≠110 := by
  have table : ∀ b c : Bool,∀ k : Fin 4,∀ d : Fin 15,
      d.val+1+5*k.val≤15 → nextMark b c k.val (d.val+1)≠110 := by decide +kernel
  let d := t-hit n k
  have l : 0<d ∧ d+5*k≤15 := by unfold d hit first date at *;omega
  have g : tag (ray (input b c) t) (port k+↑t-↑(offset n))=nextMark b c k d := by
    unfold nextMark
    apply same
    intro i
    unfold port offset d hit first date at *
    rw [settled _ _ (by omega) (by omega) (by omega)]
    congr 2 <;> omega
  rw [g]
  have z := table b c ⟨k,u⟩ ⟨d-1,by omega⟩
  dsimp only at z
  rw [show d-1+1=d by omega] at z
  exact z l.2

theorem pulse (n k t : Nat) (b c : Bool) (q : Check) (u : k<4) (e : t≤date n) :
    tag (actual n b c q t) (port k)=110 ↔ t=hit n k := by
  have g : tag (actual n b c q t) (port k)=
      tag (ray (input b c) t) (port k+↑t-↑(offset n)) := by
    apply same
    intro j
    rw [actual,west b c q t _ (by unfold port date offset at *;omega),
      show port k+↑j.val+↑t-↑(offset n)=port k+↑t-↑(offset n)+↑j.val by omega]
  rw [g]
  by_cases a : t≤hit n k
  · exact head _ _ _ _ _ u a
  exact iff_of_false (later _ _ _ _ _ u (by omega) e) (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
