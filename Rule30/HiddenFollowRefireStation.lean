import Rule30.HiddenFollowRefireStationCheck

/-!
The first generated bit is consumed again at the same physical
site. Site zero reports A OR B at tick 155, then its AND with C
at tick 375. The first report controls the third pulse. A separate
counterexample prevents inferring the same role for the second
report from its value alone.
-/
namespace Rule30.HiddenFollow.Loop.Refire
open HiddenTile HiddenTile.Relay
open Ruler (frame)

theorem East.intervene {x : Row} {j : Int} {p : Nat} (h : East x j p)
    (t k : Nat) (d : Bool) (e : j+↑k+↑t=0) :
    East (put (run x t) 0 d) (j+↑t) (Cascade.change (play p t) k d) := by
  intro i
  have z := h.track t i
  rw [frame,show j+↑i+↑t=j+↑t+↑i by omega] at z
  rw [put,Cascade.change_bit,z]
  by_cases m : i=k
  · rw [if_pos m,if_pos (by omega)]
  rw [if_neg m,if_neg (by omega)]

namespace Station
open Gate (pivot)

variable {x : Row} {a b c : Bool}

theorem inputs (h : East x (-544) (packet a b c)) :
    x 13=a ∧ x (-133)=b ∧ x (-400)=c := by
  obtain ⟨u,v,w⟩ := pins a b c
  exact ⟨(h 557).trans u,(h 411).trans v,(h 144).trans w⟩

set_option exponentiation.threshold 400 in
theorem upper (h : East x (-544) (packet a b c)) :
    East x (-246) (pivot.seed a b) := by
  intro k
  rw [show (-246:Int)+↑k= -544+↑(k+298:Nat) by omega,h,packet,
    Nat.testBit_two_pow_mul_add _ (fit c).1,if_neg (by omega),Nat.add_sub_cancel]

theorem first (h : East x (-544) (packet a b c)) : Pulse x (-78) (69+17*a.toNat) := by
  have r : East x (-78) (Gate.leading a) := by
    intro k
    rw [show (-78:Int)+↑k= -246+↑(k+pivot.width:Nat) by
      have : pivot.width=168 := rfl
      omega,upper h,Gate.seed,Nat.testBit_two_pow_mul_add _ (Gate.fit pivot b).1,
      if_neg (by omega),Nat.add_sub_cancel]
  exact r.pulse (Gate.first_check a)

theorem second (h : East x (-544) (packet a b c)) :
    Pulse x (-246) (222+17*(a || b).toNat) :=
  (upper h).pulse (Gate.second_check pivot a b)

theorem third (h : East x (-544) (packet a b c)) :
    Pulse x (-544) (495+17*((a || b) && c).toNat) 49 :=
  h.pulse (final_check a b c).1

theorem station (h : East x (-544) (packet a b c)) :
    run x 155 0=(a || b) ∧ run x 375 0=(run x 155 0 && c) := by
  have z := (upper h).track 155 91
  rw [frame,show (-246:Int)+↑(91:Nat)+↑(155:Nat)=0 by decide,Pivot.raw] at z
  rw [z]
  exact ⟨rfl,(h.track 375 169).trans (final_check a b c).2⟩

/-- Diagnostic only. In all sixteen cases the old inputs no longer
affect the later value or pulse time once site zero is assigned D. -/
theorem causal (h : East x (-544) (packet a b c)) (d : Bool) :
    let y := put (run x 155) 0 d
    run y 220 0=(d && c) ∧ Pulse y (-389) (340+17*(d && c).toNat) 204 := by
  have z : East (put (run x 155) 0 d) (-389) (post a b c d) :=
    h.intervene 155 389 d (by decide)
  have q := post_check a b c d
  exact ⟨(z.track 220 169).trans q.2,z.pulse q.1⟩

/-- Changing the later report on 001 leaves the pulse on its early
route. The earlier report is the tested control for this installation. -/
theorem late (h : East x (-544) (packet false false true)) :
    run x 375 0=false ∧ Pulse x (-544) 495 49 ∧
    Pulse (put (run x 375) 0 true) (-169) 120 424 := by
  have z := h.intervene 375 169 true (by decide)
  obtain ⟨p,q⟩ := station h
  rw [p] at q
  exact ⟨q,third h,z.pulse late_check⟩

theorem forever (h : East x (-544) (packet a b c)) {w : Data} (r : Cold x (-544) w 49)
    (n : Nat) : Warm (frame x (495+17*((a || b) && c).toNat+68*n)) (-544-78*↑n)
      (fun i => w (i+n)) := by
  rw [Ruler.add]
  exact (h.warm r (final_check a b c).1).travel n

end Station
end Rule30.HiddenFollow.Loop.Refire
