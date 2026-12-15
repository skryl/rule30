import Rule30.TwoFiveReceiver
import Rule30.Ruler

/-!
Prepare the entire left controller for a physical observation on
any right-moving ray. The source remains intact on and above the
chosen ray. The controller works unchanged for every other input
whose lower rays agree on the chosen row.
-/
namespace Rule30.Two.Feedback.Five.FromRay
open Packet Plan.Packed Routing Routing.Op
open Ruler (frame)

def wide (x : Row) (o : Int) (t : Nat) : Op :=
  ⟨t,2*t,pack (fun i => x (o+i)) (2*t),t⟩

private theorem safe (x : Row) (o : Int) (t : Nat) : (wide x o t).Safe := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  intro i j
  simp [Op.guard,agree,Op.reach,wide,ones]

def install (x : Row) (o : Int) (t : Nat) (y : Row) : Row :=
  fun i => if i<o then (wide x o t).load y (i-(o+2*t)) else x i

theorem high (x : Row) (o : Int) (t : Nat) (y : Row) (i : Int) (h : o≤i) :
    install x o t y i=x i := if_neg (by omega)

theorem low (x : Row) (o : Int) (t : Nat) (y : Row) (i : Int) (h : i<o) :
    frame (install x o t y) t i=y (i-o) := by
  let z : Row := fun j => install x o t y (j-(-(o+2*t)))
  have p := (ready (safe x o t) y).1
  have eq : LeftEq z ((wide x o t).load y) := by
    intro j hj
    rw [show z j=install x o t y (j-(-(o+2*t))) by rfl,install]
    split
    · rw [show j-(-(o+2*t))-(o+2*t)=j by omega]
    have b := p (j+↑(2*t:Nat)).toNat (by change _<2*t;omega)
    change (pack (fun i => x (o+i)) (2*t)).testBit _=
      (wide x o t).load y (-↑(2*t:Nat)+_) at b
    rw [pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(2*t:Nat)+↑(j+↑(2*t:Nat)).toNat=j by omega,
      show o+↑(j+↑(2*t:Nat)).toNat=j-(-(o+2*t)) by omega] at b
    exact b
  have a := (readied (safe x o t) eq).2 (i-o) (by omega)
  change run z t (i-o+↑t-↑(2*t:Nat))=y (i-o) at a
  unfold z at a
  rwa [Recurrent.translate,show i-o+↑t-↑(2*t:Nat)-(-(o+2*t))=i+↑t by omega] at a

def load (x : Row) (o : Int) (t : Nat) (d : Device) :=
  install x o t (Receiver.arm t d)

def origin (o : Int) (t : Nat) := Receiver.site t-(o+t)

def seed (x : Row) (o : Int) (t : Nat) : Row := fun i => x (i-origin o t)
def board (x : Row) (o : Int) (t : Nat) (d : Device) := Receiver.board t d (seed x o t)

def Good (x : Row) (o : Int) (t : Nat) (d : Device) :=
  ∀ i<o, frame x t i=Receiver.arm t d (i-o)

theorem default_good (x : Row) (o : Int) (t : Nat) (d : Device) :
    Good (load x o t d) o t d := low x o t _

variable {x z : Row} {o : Int} {t : Nat} {d : Device}

theorem Good.other (h : Good x o t d) (e : ∀ i<o, frame z t i=frame x t i) :
    Good z o t d := fun _ hi => (e _ hi).trans (h _ hi)

theorem Good.ready (h : Good x o t d) : Receiver.Ready (run (seed x o t) t) t d := by
  intro i hi
  unfold Receiver.focus seed
  rw [Recurrent.translate,show i+Receiver.site t-origin o t=i+o+↑t by unfold origin;omega]
  have a := h (i+o) (by omega)
  rwa [Int.add_sub_cancel] at a

theorem read (x : Row) (o : Int) (t : Nat) :
    run (seed x o t) t (Receiver.site t)=frame x t o := by
  unfold seed
  rw [Recurrent.translate,show Receiver.site t-origin o t=o+↑t by unfold origin;omega]
  rfl

theorem Good.pulse (h : Good x o t d) (u : Nat) :
    detector.fires (run (board x o t d) u) ↔
      u=Receiver.date t d ∧ d.action (Receiver.result (frame x t o))=0 := by
  rw [board,Receiver.pulse h.ready,read]

def distance (o : Int) (t : Nat) (d : Device) : Int :=
  let m := Receiver.rounds t
  origin o t+6*↑(Handoff.span m d+Handoff.delay m d)

theorem position (x : Row) (o : Int) (t : Nat) (d : Device) (i : Int) :
    board x o t d i=x (i-distance o t d) := by
  change x (i-6*↑(Handoff.span (Receiver.rounds t) d+
    Handoff.delay (Receiver.rounds t) d)-origin o t)=_
  congr 1
  dsimp only [distance]
  omega

theorem physical (x : Row) (o : Int) (t : Nat) (d : Device) (u : Nat) (i : Int) :
    run (board x o t d) u (i+↑u+distance o t d)=frame x u i := by
  rw [show board x o t d=fun j => x (j-distance o t d) from funext (position x o t d),
    Recurrent.translate,Int.add_sub_cancel]
  rfl

end Rule30.Two.Feedback.Five.FromRay
