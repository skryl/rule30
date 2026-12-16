import Rule30.PentaTollSwiftBootSoloDownRun

/-! Four actual contacts on the decrement installation let a second
consecutive zero send 011. The two extra ones are separate pulses,
52 ticks apart at sites 3 and −21. The input, firmware and western
restoration law are unchanged. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
open Down (low high q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def late (x : Row) (j : Nat) := run x (69537*j+400) (-21)
def Live (x : Row) := Down.Live x ∧ ∀j,late x j=zero x j
def send (x : Row) (j : Nat) := Down.send x j ++
  ((if zero x j then [true] else [])++(if late x j then [true] else []))
def pulses (x : Row) (j : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => send x j++pulses x (j+1) k

theorem clock (a b : Bool) :
    (evolve (Plan.Packed.join 1 19 140453 (Five.packet (Key.burst.result (a,b)))) 4).testBit 18=
      (!a && !b) := by
  cases a <;> cases b <;> decide +kernel

theorem meter {x y : Row} {a b : Bool}
    (v : Five.Held x (Dense.load Key.burst.list y) (Key.burst.addr (a,b))) :
    run x 56 (-21)=(!a && !b) := by
  rw [Key.list,Five.Device.tape_append] at v
  have g := Key.through (k:=.burst) (p:=(a,b)) v
  have m : Five.Held (Recurrent.frame x 4)
      (Dense.load [140453,140453,140453,136046,140453] y) (Key.burst.result (a,b)) := g
  have r := Routing.Op.readied (y:=Dense.load [140453,140453,136046,140453] y)
    (Dense.shielded (show Dense.safe 140453=true by decide +kernel)) m.base
  have t : Has (Recurrent.frame x 4) (-19) 19 140453 := r.1
  have s := t.append (m:=8) m.data
  have f := s.after (m:=19) 4 (by decide)
  have z : run (Recurrent.frame x 4) 4 3=(!a && !b) :=
    (f 18 (by decide)).symm.trans (clock a b)
  unfold Recurrent.frame at z
  rw [Recurrent.translate,←run_add] at z
  exact z

theorem live (a : Bool) (w : List Bool) : Live (Down.control.raw a w) := by
  have v := Down.live a w
  refine ⟨v,fun j=>?_⟩
  let x := Down.control.raw a w
  have r : Five.Held (run x (69537*j+344)) (Dense.load Key.burst.list
      (Key.burst.endTape Down.control.destination (gate (Eye.flight Down.control.tape))))
      (Key.burst.addr (q x j,seen x j)) := Down.control.packet a w j
  have g := meter (a:=q x j) (b:=seen x j) r
  rw [←run_add] at g
  exact g.trans (v j).2.2.symm

theorem dates (j : Nat) :
    69537*j+344<69537*j+345 ∧ 69537*j+345<69537*j+348 ∧
    69537*j+348<69537*j+400 ∧ 69537*j+400<69537*(j+1) := by omega

theorem Live.output {x : Row} (h : Live x) (j : Nat) :
    send x j=if seen x j then (if q x j then [true] else [])
      else if q x j then [false] else [false,true,true] := by
  rw [send,h.1.send_eq,h.2,(h.1 j).2.2]
  cases seen x j <;> cases q x j <;> rfl

theorem append (x : Row) (j m n : Nat) :
    pulses x j (m+n)=pulses x j m++pulses x (j+m) n := by
  induction m generalizing j with
  | zero => simp [pulses]
  | succ m ih =>
    rw [Nat.succ_add,pulses,pulses,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
