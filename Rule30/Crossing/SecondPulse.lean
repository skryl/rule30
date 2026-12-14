import Rule30.Crossing.SecondImage

/-!
At tick 18 a raw cell, twelve rays to the right of the pair, supplies
the late control. Editing it just once, after the first packet has
already been formed, flips exactly the high bit in the second packet.
The incomplete part of the computation continues unchanged to the left.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)
open Double (change)

def pulse (x : Row) (m : Bool) := tap (front x 3) 12 m
def received (x : Row) (m : Bool) := front (pulse x m) 5

variable {x : Row} {a b d v : Bool}

theorem Mark.control (h : Mark x a d true v) : front x 3 12 = v := by
  have p := h.2.after (m:=14) 3 (by decide) 12 (by decide)
  have z : (evolve (tag a d true v) 3).testBit 12 = v := by
    cases a <;> cases d <;> cases v <;> decide +kernel
  exact p.symm.trans z

theorem Mark.flipped (h : Mark x a d true v) (m : Bool) :
    pulse x m 12 = (v ^^ m) := by
  simp [pulse,tap,h.control]

theorem received_same (x : Row) (m : Bool) : Same (received x m) (second x) 0 := by
  rw [received,show second x=front (front x 3) 5 from combine x 3 5]
  intro i hi
  apply light_cone
  intro j _ up
  simp [pulse,tap,show j≠12 by omega]

theorem Mark.retained (h : Mark x a d true v) (m : Bool) :
    (residual a d).Present (received x m) :=
  Op.Present.other h.present (received_same x m)

private def revised (a d v m : Bool) :=
  (evolve (tag a d true v) 3 &&& ones 14) ^^^ (m.toNat <<< 12)

private theorem revised_bit : ∀ a d v m : Bool, ∀ j : Fin 14,
    (revised a d v m).testBit j.val =
      ((evolve (tag a d true v) 3).testBit j.val ^^ (decide (j.val=12) && m)) := by
  decide +kernel

private theorem directed : ∀ a d v m : Bool, ∀ k : Fin 4,
    agree 6 (evolve (join 1 14 (revised a d v m) k.val) 5)
      (Switch.packet (a ^^ d) (d ^^ v ^^ m)) = true := by decide +kernel

theorem Mark.received (h : Mark x a d true v) (m : Bool) :
    Switch.bank (received x m) (a ^^ d) (d ^^ v ^^ m) := by
  have z : Has (pulse x m) 0 14 (revised a d v m) := by
    intro j hj
    have e := h.2.after (m:=14) 3 (by decide) j hj
    rw [show (0:Int)+↑(3:Nat)+↑j=0+↑j+↑(3:Nat) by omega] at e
    rw [pulse,tap,front,←e,revised_bit _ _ _ _ ⟨j,hj⟩]
    simp [show ((j:Int)=12) ↔ j=12 by omega]
  let f (i : Nat) := pulse x m (0+↑(14:Nat)+i)
  have r : Has (pulse x m) (0+↑(14:Nat)) 2 (pack f 2) := by
    intro i hi
    simp [pack_bit,hi,f]
  have p := ((z.append r).after (m:=6) 5 (by decide)).replace
    (m:=6) (b:=Switch.packet (a ^^ d) (d ^^ v ^^ m)) (by decide)
    (directed a d v m ⟨_,pack_lt f 2⟩)
  intro i hi
  rw [p _ hi,Waves.received,front]
  congr 1;omega

def rewrote (x : Row) (f : Pair) (m : Bool) (g : Pair) :=
  change (received (wrote x f) m) g.1 g.2

def onward (x : Row) (f : Pair) (m : Bool) (g : Pair) :=
  finish (rewrote x f m g)

theorem received_clean (x : Row) : received x false = second x := by
  have e : pulse x false = front x 3 := by funext j;simp [pulse,tap]
  rw [received,e,←combine];rfl

theorem onward_clean (x : Row) : onward x clean false clean = stage x 1 := by
  rw [onward,rewrote,received_clean,←none,out,again]

/-- The incoming signal is read between the two writes, on the
physical trajectory. It can be edited independently of both packets. -/
theorem control {ps : List Pair} (h : Ready x (true,v) ((a,b)::ps)) :
    run x 18 (-4) = v := by
  have z := (arrived (supply (a:=a) (b:=b) (ps:=ps) h.1).1 h.2).control
  rw [first,Connect.local_eq,←combine] at z
  exact z

theorem pulse_pass {p : Pair} {ps : List Pair}
    (h : Ready x (true,v) (p::ps)) (f : Pair) (m : Bool) (g : Pair) :
    let r := earlier (true,v) p f
    let q := (r.1 ^^ r.2 ^^ g.1,r.2 ^^ v ^^ m ^^ g.2)
    Switch.bank (wrote x f) r.1 r.2 ∧ pulse (wrote x f) m 12 = (v ^^ m) ∧
    Switch.bank (rewrote x f m g) q.1 q.2 ∧
    Ready (onward x f m g) (dispatch r q) ps := by
  have cmd := (supply (a:=p.1) (b:=p.2) (ps:=ps) h.1).1
  have z := first_edit cmd h.2 f
  have w := Double.rewrite (z.received m) g.1 g.2
  have e : Same (second (wrote x f)) (rewrote x f m g) 0 := by
    intro j hj
    exact ((received_same _ m j hj).symm.trans (Double.same _ _ _ j hj))
  have q := z.present
  have u := Op.Present.other q (y:=rewrote x f m g) (fun j hj => (e j hj).symm)
  have guard := safe_residual _ _ q e
  rw [Connect.turn_eq,Connect.turn_eq] at guard
  have r := (h.diagnostic f clean).2.2.2.1
  rw [out,again,show change (second (wrote x f)) clean.1 clean.2 = second (wrote x f)
    from Double.unchanged _] at r
  exact ⟨z.packet,z.flipped m,w,fun j hj => (guard j hj).symm.trans (r j hj),emit u w⟩

end Rule30.PhaseReader.Memory.Route.Waves
