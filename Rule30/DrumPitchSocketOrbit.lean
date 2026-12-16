import Rule30.DrumPitchSocketTape

/-! Every active visit exposes both data cells. After initialization, a third physical cell carries their NAND. Both inputs can be changed independently, including at late visits. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta
variable {x : Row} {p : Policy} {n j k : Nat} {u : Data}

def station (x : Row) (k : Nat) := shift (run x (39*k-17)) (7+18*(k:Int))

theorem transition (n : Nat) (x : Row) (k : Nat) :
    station x (k+blocks n)=stepBy (release (Tern.frame x k)) (blocks n-1) := by
  funext i
  rw [station,DrumMirror.Rail.shift,stepBy,Recurrent.frame,release,shifted]
  unfold Tern.frame
  rw [← run_add,Recurrent.translate,← run_add]
  unfold blocks
  congr 1 <;> omega

theorem Fresh.store (h : Fresh p n j x u) :
    Stored p n (j+1) (stepBy (release x) (blocks n-1)) u := by
  intro m
  have z := (h m).next
  rw [select,oriented] at z
  exact z

theorem Fresh.next (h : Fresh p n j x u) :
    Fresh p n (j+1) (Tern.frame x (blocks n)) u ∧
    (active (mode p (j+1))=true →
      Tern.frame x (blocks n) 4=status (turn (lane p (j+1)) u)) := by
  have z := h.store.enter
  rw [aligned,show 1+(blocks n-1)=blocks n by unfold blocks;omega] at z
  exact z

theorem Fresh.later (h : Fresh p n j x u) (d : Nat) :
    Fresh p n (j+d) (Tern.frame x (due n d)) u := by
  induction d with
  | zero => rw [due,Nat.mul_zero,zero];exact h
  | succ d ih =>
    rw [due,Nat.mul_succ,compose,← Nat.add_assoc]
    exact ih.next.1

theorem Fresh.write (h : Fresh p n j x u) (e : active (mode p j)=true) (v : Data) :
    Fresh p n j (patch x (turn (lane p j) v)) v := fun m => (h m).write e _

theorem Fresh.rear (h : Fresh p n j x u) (e : active (mode p j)=true) :
    x 2=Duplex.rear (turn (lane p j) u) := ((h 0).open e).pins.2

theorem Fresh.arrival (h : Fresh p n j x u) : x (-1)=expected p j u := by
  have z := (h 0).pins 0 (by unfold blocks;omega)
  rw [Tern.pin,zero] at z
  exact z

theorem Fresh.trial (h : Fresh p n j x u) (l : k≤n) (e : active (mode p j)=true) :
    Stored p n (j+1) (stepBy (fire (Tern.frame x (5*k+4))) (5*(n-k)+5))
      (reverseAt (lane p j) u) := by
  intro m
  have z := (h m).flip l e
  rw [select,← correction,oriented] at z
  exact z

variable (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)

theorem epoch : Fresh p n j (Tern.frame (row p n u tail) (due n j)) u := by
  have a := (boot p n u tail).later j
  rw [Nat.zero_add] at a
  exact a

theorem previous (l : 0<j) :
    Stored p n j (station (row p n u tail) (due n j)) u := by
  cases j with
  | zero => exact False.elim (by omega)
  | succ j =>
    rw [due,Nat.mul_succ,transition]
    exact (epoch p n u tail j).store

theorem input (e : active (mode p j)=true) :
    let x := Tern.frame (row p n u tail) (due n j)
    let d := turn (lane p j) u
    x (-1)=front d ∧ x 2=rear d ∧ (0<j → x 4=status d) := by
  have a := epoch p n u tail j
  refine ⟨((a 0).open e).pins.1,a.rear e,?_⟩
  intro l
  cases j with
  | zero => omega
  | succ j =>
    rw [due,Nat.mul_succ,compose]
    exact (epoch p n u tail j).next.2 e

theorem arrival : Tern.pin (row p n u tail) (due n j)=expected p j u :=
  (epoch p n u tail j).arrival

theorem pinTrace (i : Nat) (h : i<blocks n) :
    Tern.pin (row p n u tail) (due n j+i)=(decide (i=0) && expected p j u) := by
  rw [Tern.pin,compose]
  exact ((epoch p n u tail j) 0).pins i h

theorem columns (k : Nat) (h : k≤n+1) :
    Tern.lamp (row p n u tail) (due n j+(5*k+2))=false ∧
    Tern.lamp (row p n u tail) (issue n j k)=(decide (k≤n) && expected p j u) := by
  rw [← atLamp,← atLamp,issue,compose,compose (row p n u tail) (due n j) (5*k+4),atLamp,atLamp]
  exact ((epoch p n u tail j) 0).lamps h

theorem emits (k : Nat) (h : k≤n) :
    Tern.lamp (row p n u tail) (due n j+(5*k+2))=false ∧
    Tern.lamp (row p n u tail) (issue n j k)=expected p j u := by
  have z := columns p n u tail j k (by omega)
  rw [decide_eq_true h,Bool.true_and] at z
  exact z

end Rule30.DrumPitch.Carry.Duplex.Socket
