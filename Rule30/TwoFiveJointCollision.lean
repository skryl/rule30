import Rule30.TwoFiveJoint

/-!
Intervene on precisely ray 200 at the geometric zero observation.
Twelve ticks after the arithmetic entrance, the entire row up to
ray 185 is that of the opposite geometric decision. This includes
both signed-operation cells, the low digit and all higher digits.
-/
namespace Rule30.Two.Feedback.Five.Joint.Collision
open Packet Plan.Packed
open Rotor.Front.Pair.Compass.DoubleTape.Direction (gateWord)
open Ruler (frame)

private def input (w : Nat) (h : Bool) (s : Nat) :=
  join 1 6 w (join 1 20 (gateWord false true false h) s)

private def altered (z : Nat) := evolve z 1 ^^^ 2^22

set_option maxHeartbeats 16000000 in
private theorem table (w : Fin 64) (h : Bool) (s : Fin 64) :
    let z := input w.val h s.val
    agree 8 (evolve (altered z) 11) (evolve (input w.val (!h) 0) 12)=true ∧
      agree 8 (evolve z 12) (evolve (input w.val h 0) 12)=true := by
  decide +revert +kernel

private def suffix (x : Row) : Fin 64 := ⟨pack (fun i => x (204+i)) 6,pack_lt _ _⟩

private theorem full {x : Row} {w : Fin 64} {h : Bool} (a : Has x 178 6 w.val)
    (b : Has x 184 20 (gateWord false true false h)) :
    Has x 178 32 (input w.val h (suffix x).val) := by
  have z : Has x 204 6 (suffix x).val := by
    intro i hi
    simp [suffix,pack_bit,hi]
  exact a.append (b.append z)

private theorem after {x : Row} {n w r : Nat} (a : Has x 178 n w) (t : Nat)
    (lo : r+2*t≤n) : Has (frame x t) 178 r (evolve w t) := by
  intro i hi
  rw [a.after t lo _ hi,frame]
  congr 1
  omega

private theorem flip {x : Row} {w : Nat} (a : Has x 178 32 w) :
    Has (FromRay.change x 1 200) 178 30 (altered w) := by
  have p := after (r:=30) a 1 (by decide)
  intro i hi
  rw [altered,Nat.testBit_xor,Nat.testBit_two_pow,p i hi,FromRay.change,Recurrent.toggle]
  by_cases e : i=22
  · subst i
    simp
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem swap {x y : Row} {h : Bool} (a : Has x 184 20 (gateWord false true false h))
    (b : Has y 184 20 (gateWord false true false (!h))) (same : ∀ j<184, x j=y j)
    (i : Int) (hi : i<186) :
    frame (FromRay.change x 1 200) 11 i=frame y 12 i := by
  by_cases lo : 178≤i
  · let w : Fin 64 := ⟨pack (fun j => x (178+j)) 6,pack_lt _ _⟩
    have e : Has x 178 6 w.val := by
      intro j hj
      simp [w,pack_bit,hj]
    have f : Has y 178 6 w.val := by
      intro j hj
      rw [←same _ (by omega)]
      exact e _ hj
    have r := (after (r:=8) (flip (full e a)) 11 (by decide)).replace
      (m:=8) (by decide) (table w h (suffix x)).1
    have s := (after (r:=8) (full f b) 12 (by decide)).replace
      (m:=8) (by decide) (table w (!h) (suffix y)).2
    have z := (r (i-178).toNat (by omega)).symm.trans (s _ (by omega))
    rwa [show 178+↑(i-178).toNat=i by omega] at z
  have q : frame (FromRay.change x 1 200) 11 i=frame (frame x 1) 11 i := by
    apply light_cone
    intro j _ top
    exact if_neg (by omega : j≠200)
  rw [q,←Ruler.add]
  apply light_cone
  intro j _ top
  by_cases e : j<184
  · exact same j e
  have f (u v : Bool) (s : Fin 18) :
      (gateWord false true false u).testBit s.val=(gateWord false true false v).testBit s.val :=
    by decide +revert +kernel
  rw [show j=184+↑(j-184).toNat by omega,←a _ (by omega),←b _ (by omega)]
  exact f _ _ ⟨(j-184).toNat,by omega⟩

end Rule30.Two.Feedback.Five.Joint.Collision
