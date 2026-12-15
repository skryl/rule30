import Rule30.DoubleTapeProbeOctet

/-! Causal feedback through the written digit. The geometric
sample controls the low two-bit write. One tick later its actual
zero test is available. The high bit at the next opening is the
earlier high bit XOR this test, even if the two written cells
are independently replaced before the test. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def pre (d : Digit) (b : Bool) := b ^^ decide (d.val<2)
def wire (x : Row) := frame x 1 (-9)
def update (x : Row) := x (-10) ^^ wire x

variable {x y : Row} {d : Digit} {r b : Bool} {n i : Nat}

def control (x : Row) := !x (-9)

theorem wire.zero (x : Row) : wire x=(decide (value x=0) ^^ control x) := by
  rw [wire,tick,control]
  change (x (-9) ^^ (x (-8) || x (-7)))=(decide ((x (-7)).toNat+2*(x (-8)).toNat=0) ^^ !x (-9))
  cases x (-9) <;> cases x (-8) <;> cases x (-7) <;> decide

theorem Ready.early (h : Ready x r d b n) :
    frame x 16 (-10)=pre d b ∧ frame x 16 (-9)=(!r) := by
  have ok : ∀ m, ∀ k : Digit, ∀ g, code m k g<2^8 ∧
      8≤Quick.clear (code m k g ||| (3415 <<< 8)) 20 9 ∧
      10≤Quick.clear (nine (code m k g) 8) 12 2 := by decide +kernel
  obtain ⟨a,c,e⟩ := ok r d b
  have p := Wheel.probe (w:=8) h.2 h.1.probe.1 a c e
  let w := (frame x 11 1).toNat
  have g : Fits (frame x 11) 1 1 w := by
    intro j hj
    rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
    unfold w
    cases frame x 11 1 <;> decide
  have sz : ∀ m, ∀ k : Digit, ∀ u v, panel (code m k u) 8 v<2^11 := by decide +kernel
  have f := p.join g (sz _ _ _ _)
  have q : ∀ m, ∀ k : Digit, ∀ u v : Bool, ∀ t : Fin 2,
      LowEq (evolve (panel (code m k u) 8 v ||| (t.val <<< 11)) 5)
        (2*(!m).toNat+(pre k u).toNat) 2 := by decide +kernel
  have s : Fits (frame (frame x 11) 5) (-10) 2 (2*(!r).toNat+(pre d b).toNat) := by
    intro j hi
    exact (Receiver.Wave.Dispatch.read f 5 j (by omega)).trans
      ((q r d b (sample x) ⟨w,Nat.lt_succ_of_le (Bool.toNat_le _)⟩).read j hi)
  rw [←Ruler.add] at s
  exact ⟨(s 0 (by decide)).trans ((show ∀ m t : Bool, (2*m.toNat+t.toNat).testBit 0=t by decide) _ _),
    (s 1 (by decide)).trans ((show ∀ m t : Bool, (2*m.toNat+t.toNat).testBit 1=m by decide) _ _)⟩

theorem Ready.control (h : Ready x r d b n) : Bank.control (frame x 16)=r := by
  rw [Bank.control,h.early.2,Bool.not_not]

theorem Ready.zero (h : Ready x r d b n) :
    frame x 17 (-9)=(decide ((turn d (decide (n=0))).val=0) ^^ r) := by
  rw [show 17=16+1 by decide,Ruler.add,←h.low.write]
  rw [←h.control]
  exact Bank.wire.zero _

/-- All sixteen possible four-bit words at tick 16 yield valid next
openings. Only the upper material has to be retained. -/
theorem Ready.retain (h : Ready x r d b (n+1))
    (a : ∀ j≥(-6:Int), y j=frame x 16 j) :
    Ready (frame y 64624) (Bank.control y) (digit y) (update y) n := by
  let s := digit y+1
  let c := pre s (y (-10))
  have e := h.change (Bank.control y) s c
  have k : pred s=digit y := (show ∀ u : Digit, pred (u+1)=u by decide) _
  have eq : ∀ j≥(-10:Int), y j=frame (set x (Bank.control y) s c) 16 j := by
    intro j hj
    by_cases t : j= -10
    · rw [t,e.early.1]
      exact (show ∀ z : Digit, ∀ q, q=pre z (pre z q) by decide +kernel) s _
    by_cases u : j= -9
    · rw [u,e.early.2,Bank.control,Bool.not_not]
    apply same_two _ _ j (by omega)
    · intro i lo
      rw [a i lo,Ruler.same (set.high x (Bank.control y) s c) _ _ lo]
    rw [e.low.write,decide_eq_false (by omega),turn,if_neg (by decide),k]
    rfl
  have m : carry (Bank.control y) s c=update y := by
    rw [update,Bank.wire.zero]
    exact (show ∀ u : Digit, ∀ q m, carry m (u+1) (pre (u+1) q)=(q ^^ (decide (u.val=0) ^^ m))
      by decide +kernel) (digit y) _ _
  have t := e.tick
  rw [k,m,show 64640=16+64624 by decide,Ruler.add] at t
  exact t.same (Ruler.same eq _)

theorem Ready.write (h : Ready x r d b (n+1)) :
    let y := frame x 16
    value y=(pred d).val ∧ wire y=(decide (value y=0) ^^ r) ∧
    Ready (frame x 64640) r (digit y) (y (-10) ^^ wire y) n := by
  have u := h.low.write
  rw [decide_eq_false (by omega)] at u
  have a := h.retain (y:=frame x 16) (fun _ _ => rfl)
  rw [←Ruler.add,h.control] at a
  exact ⟨u,by rw [Bank.wire.zero,h.control],a⟩

theorem Ready.edit (h : Ready x r d b (n+1)) (u : Digit) :
    let y := Wheel.set (frame x 16) u
    wire y=(decide (u=0) ^^ r) ∧
    Ready (frame y 64624) r u (pre d b ^^ (decide (u=0) ^^ r)) n := by
  let y := Wheel.set (frame x 16) u
  have g : Bank.control y=r := by
    unfold Bank.control y
    rw [Wheel.set.outside _ _ _ (by decide) (by decide),h.early.2,Bool.not_not]
  have v : value y=u.val := congrArg Fin.val (Wheel.set.digit _ _)
  have q : wire y=(decide (u=0) ^^ r) := by
    rw [Bank.wire.zero,g,v,(show ∀ k : Digit, decide (k.val=0)=decide (k=0) by decide) u]
  have t := h.retain (y:=y) (Wheel.set.high _ _)
  have top : y (-10)=pre d b := (Wheel.set.outside _ _ _ (by decide) (by decide)).trans h.early.1
  rw [update,top,g,q,show digit y=u from Wheel.set.digit ..] at t
  exact ⟨q,t⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
