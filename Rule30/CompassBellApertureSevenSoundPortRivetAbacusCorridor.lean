import Rule30.CompassBellApertureSevenSoundPortRivetAbacusLoad

/-! Two forms of admission, each with its own downstream
invariant. The live form is a regenerating extended packet.
The quiet form carries a length of undisturbed field. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
set_option maxRecDepth 7000
open Ballot

def Hot (x : Row) (b : Int) :=
  ∃z : Row,Train.Ready z (b+82) ∧ x=run z 100

structure Cold (x : Row) (b : Int) : Prop where
  field : Lower x (b+656) 6
  off : Off x b

def Armed (x : Row) (b : Int) (g : Bool) := if g then Hot x b else Cold x b
def action (x : Row) (b : Int) (u : Bool) := if u then flip x b else x
def Sends (x : Row) (b : Int) :=
  ∀i : Nat,Canal.First x (b-41*↑i) (158+129*i) ∧
    Pulse (run x (158+129*i)) (b-41*↑i)
def Signal (x : Row) (b : Int) (g : Bool) := if g then Sends x b else Off x b

variable {x : Row} {b : Int} {t : Nat} {g u : Bool}

theorem clocked (l : Lower x b t) (h : Off x b) (i : Nat) :
    Lower (run x i) b (t+i) := by
  induction i with
  | zero => exact l
  | succ i ih =>
    have a := h 0 i
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at a
    exact ih.next a

theorem advanceOff (h : Off x b) (k i : Nat) : Off (run x i) (b-41*↑k) := by
  intro j t
  rw [←run_add,show b-41*↑k-41*↑j=b-41*↑(k+j:Nat) by omega]
  exact h _ _

theorem Hot.entrance (h : Hot x b) : Screen.Seen x b 74 126 Train.west100 := by
  obtain ⟨z,l,rfl⟩ := h
  have a := (Train.segment (y:=run z) (s:=0) l (Screen.ordinary _ _ _ _)).1
  rw [show b+82-82=b by omega] at a
  exact a

theorem Hot.sends (h : Hot x b) : Sends x b := by
  obtain ⟨z,l,rfl⟩ := h
  intro i
  obtain ⟨⟨f,a⟩,q⟩ := l.pulse.arrival (i+2)
  rw [show b+82-41*↑(i+2:Nat)=b-41*↑i by omega,
    show 129*(i+2)=100+(158+129*i) by omega] at f a q
  rw [run_add] at f q
  refine ⟨⟨f,fun t r=>?_⟩,q⟩
  rw [←run_add]
  exact a _ (by omega)

theorem Cold.lower (h : Cold x b) : Lower x b 9 := by
  have a := Fork.westward h.field 16
  rw [show b+656-41*↑(16:Nat)=b by omega] at a
  exact a.phase (by decide)

theorem Armed.bit (h : Armed x b g) : x (b+50)=g := by
  cases g with
  | true => exact (Train.earlyRead (Hot.entrance h)).1
  | false =>
    rw [show b+50=b+656-↑(606:Nat) by omega,Cold.field h]
    decide +kernel

theorem Armed.clock (h : Armed x b g) : Lower x b 9 := by
  cases g with
  | true => exact (Hot.entrance h).1.phase (by decide)
  | false => exact Cold.lower h

theorem Armed.bitAfter (h : Armed x b g) (u : Bool) : action x b u (b+50)=(g ^^ u) := by
  cases u <;> simp [action,flip,Gate.switch,h.bit]

theorem Armed.signal (h : Armed x b g) (u : Bool) :
    Signal (action x b u) b (g ^^ u) := by
  cases g <;> cases u
  · exact Cold.off h
  · have q := editArrival (Cold.field h)
    exact fun i=>deliver q.1 q.2 i
  · exact Hot.sends h
  exact (Train.vetoEight (Hot.entrance h)).1

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
