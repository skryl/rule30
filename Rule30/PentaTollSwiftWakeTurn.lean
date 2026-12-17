import Rule30.PentaTollSwiftWake
import Rule30.PentaTollSwiftBootSoloRipple

/-!
The same burst packet and western loader as the binary adder, with
the phase table set to complement the returning bit on each turn.
Site 3 produces that complement two ticks into the turn. The next
packet receives it at site 5. The two adder gates remain active.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.HiddenTile
open Bounce.Pulse (gate5)
open Bounce.Pulse.Ripple (flagContacts)
open Transit.Front (Rays)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def flipStation : Phase := ⟨fun q _ => !q⟩

def Ready (x : Row) :=
  ∃ q r, Five.Held x flipStation.tape (Key.burst.addr (q,r))

def install (q r : Bool) (e : Row) : Row := fun i =>
  if i<0 then flipStation.tape i else
    if i<8 then (Five.packet (Key.burst.addr (q,r))).testBit i.toNat else e i

def blank (q : Bool) := install q false (fun _ => false)

variable {x : Row} {b : Int}

theorem initial (q r : Bool) (e : Row) : Ready (install q r e) := by
  refine ⟨q,r,?_,?_⟩
  · intro i l
    rw [install,if_pos l]
  intro i l
  rw [install,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem Ready.step (h : Ready x) :
    Ready (run x 69537) ∧ run x 69537 5=(!x 5) := by
  obtain ⟨q,r,v⟩ := h
  have f : Five.Held x flipStation.tape (EyeLatch.address q r) := v
  have u := Key.burst.carries flipStation.destination (q,r)
    (y:=Rule30.Penta.Toll.gate (Eye.flight flipStation.tape))
    (x:=x) ⟨v.base.trans flipStation.steady,v.data⟩
  have a := egress (y:=Eye.flight flipStation.tape) u
  rw [Rule30.Penta.Toll.more] at a
  have g := Attach.landed a
  have w := warm flipStation.tape (flipStation.update q r) (Attach.east (run x 69193))
  rw [←g,←run_add,show 69193+344=69537 by decide] at w
  have m (z : Row) (q r : Bool) (e : Five.Held z flipStation.tape (Eye.state q r)) :
      Ready z ∧ z 5=q :=
    ⟨⟨q,r,e⟩,(EyeLatch.read (q:=q) (b:=r) e).2.1⟩
  rw [(EyeLatch.read f).2.1]
  exact m _ _ _ w

theorem Ready.all (h : Ready x) (k : Nat) : Ready (run x (69537*k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.step.1

theorem Ready.contacts (h : Ready x) :
    run x 2 3=(!x 5) ∧ run x 1 5=(!(x 5 && x 4)) ∧ run x 2 5=(x 5 ^^ x 4) := by
  obtain ⟨q,r,v⟩ := h
  have f : Five.Held x flipStation.tape (EyeLatch.address q r) := v
  rw [(EyeLatch.read f).2.1,(EyeLatch.read f).1]
  have u : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape flipStation.destination (Rule30.Penta.Toll.gate (Eye.flight flipStation.tape))))
      (Key.burst.addr (q,r)) := ⟨v.base.trans flipStation.steady,v.data⟩
  rw [Key.list,Five.Device.tape_append] at u
  exact ⟨(flagContacts u).2.1,gate5 u⟩

theorem Ready.returned (h : Ready x) (k : Nat) :
    let t := 69537*k
    run x (t+69537) 5=run x (t+2) 3 ∧
    run x (t+2) 3=(!run x t 5) ∧
    run x (t+1) 5=(!(run x t 5 && run x t 4)) ∧
    run x (t+2) 5=(run x t 5 ^^ run x t 4) := by
  dsimp only
  have a := h.all k
  simp only [run_add]
  exact ⟨a.step.2.trans a.contacts.1.symm,a.contacts⟩

theorem Ready.west (h : Ready x) (k : Nat) : West (run x (69537*k)) := by
  have a := h.all k
  obtain ⟨_,_,z⟩ := a.step.1
  obtain ⟨_,_,w⟩ := a
  exact fun i l => (z.base i l).trans (w.base i l).symm

theorem Ready.changes (h : Ready x) (k : Nat) : Change x k := by
  have f := h.returned k
  rw [Change,f.1,f.2.1]
  simp

theorem Ready.rays (h : Ready x) (e : Clear x b) :
    ∃ r, Rays x 69537 r ∧ ∀ i, (5:Int)-↑(69537*2^i:Nat)-69537≤r i ∧ r i<b := by
  have pick (i : Nat) := located h.west e (Nat.two_pow_pos i) (Nat.le_refl _) (h.changes _)
  exact ⟨fun i => Classical.choose (pick i),
    fun i => (Classical.choose_spec (pick i)).1,
    fun i => (Classical.choose_spec (pick i)).2⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
