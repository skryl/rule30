import Rule30.LampStopMeterLiveEdit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000

/-!
Translate a live charge and its counterfactual into the western detector.
Both bit values use the very same installed terminal patch. The altered
instant changes the generated pixel alone, never an input field.
-/
namespace Field.Machine.Finite.Beacon.Cap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Row} {e i m N : Nat} {c b z : Bool} {u w : List Bool}

theorem extend (p : Tap.Entry x e i c) (s : Tap.Installed x e u) :
    Tap.Entry (attach x 20 normalize) (e+266) i c ∧
    Tap.Installed (attach x 20 normalize) (e+266) (u++normalize) := by
  have a := s.1
  constructor
  · intro d
    obtain ⟨n,l,g,h⟩ := p d
    refine ⟨n,l,g,Fixed.localState g h ?_⟩
    intro j v
    rw [line,line,attach,show width normalize=266 by rfl,if_neg (by omega)]
    congr 1
    omega
  refine ⟨by rw [count,show width normalize=266 by rfl];omega,?_⟩
  intro n
  rw [pack]
  funext j
  by_cases l : j<width u
  · rw [early _ _ Ripple.tail _ l,←s.2 n,drop,drop,line,line,attach,show width normalize=266 by rfl,
      if_neg (by omega)]
    congr 1
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : width u≤j)
  rw [late,drop,line,attach,show width normalize=266 by rfl,
    if_pos (by omega),show ((↑(20+266:Nat):Int)-(↑(n+(e+266):Nat)-↑(n+(width u+r):Nat))).toNat=r by omega]

def flipped (x : Row) (e i : Nat) (c b : Bool) :=
  Dispatch.diagnostic x (Charge.moment i) (Charge.pin (e+266) i) (!(c && b))

theorem live (p : Tap.Entry x e i c) (s : Tap.Installed x e (Charge.word b++w))
    (r : Works (register c) (register z) w m) (l : N≤i+Charge.toll (!b) c+m) :
    run (final x 20 N) (Charge.moment i) (Charge.pin (e+266) i)=(c && b) ∧
    (hit (flipped (final x 20 N) e i c b) ↔ i+Charge.toll (!b) c+m=N) := by
  obtain ⟨f,d⟩ := extend p s
  rw [List.append_assoc] at d
  have g := (Charge.effect f d (r.follow (reset z))).generated
  have v := Charge.through f d (r.follow (reset z))
  rw [Charge.observed,g] at v
  refine ⟨?_,?_⟩
  · rw [final,untouched (by unfold Charge.pin Dispatch.site;omega)]
    exact g
  have a : due 5 (N+15) true%30=22 := by simp [due];omega
  have t : due 5 (N+15) true≤due 5 (i+Charge.toll (!b) c+(m+15)) true := by unfold due;omega
  rw [flipped,final,compare (fun j h => clock _ _ _ _ (by omega))
    (by unfold Charge.pin Dispatch.site;omega) (by unfold Charge.moment;omega) a (by
      intro u e
      rw [v _ (by omega),decide_eq_false (by omega : u≠due 5 (i+Charge.toll (!b) c+(m+15)) true),
        Bool.xor_false]),v _ t,beat,show (due 5 (N+15) true+24*0)%30=22 by omega,
    show (pattern 0).testBit 22=true by decide]
  simp [due]
  omega

end Field.Machine.Finite.Beacon.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
