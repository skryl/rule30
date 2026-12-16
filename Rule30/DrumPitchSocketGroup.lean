import Rule30.DrumPitchSocketSwitch

/-! Six five-block groups. Every group has the same length, including a silent branch and a final orientation change. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def unit (g : Kind) (i : Nat) := seq (index g 0 i)
def rem3 (g : Kind) := unit g 3++unit g 4
def rem2 (g : Kind) := unit g 2++rem3 g
def rest (g : Kind) := unit g 1++rem2 g
def cmd (g : Kind) := unit g 0++rest g
def src (g : Kind) (u : Data) (i : Nat) := (spec (index g u i)).input
def dest (g : Kind) (u : Data) := (spec (index g u 4)).output
def entry (u : Data) := src 0 u 0
def lit (g : Kind) := decide (g.val<2)
def activeGroup (g : Kind) := decide (g=0)
def start (a : Bool) : Kind := if a then 0 else 2
def middle (a : Bool) : Kind := if a then 1 else 2
def close (a r : Bool) : Kind := if a then (if r then 5 else 4) else (if r then 3 else 2)
def core (a : Bool) (u : Data) := if a then inside u else entry u

theorem formats : ∀a r u,src (start a) u 0=entry u ∧
    dest (start a) u=core a u ∧ src (middle a) u 0=core a u ∧
    dest (middle a) u=core a u ∧ src (close a r) u 0=core a u ∧
    dest (close a r) u=entry (turn r u) := by decide +kernel

theorem main : ∀g u,lit g=true → index g u 4=outAt u := by decide +kernel

theorem rows : ∀g u,∀i : Fin 5,
    unit g i.val=seq (index g u i.val) ∧
    (i.val<4 → (spec (index g u i.val)).output=src g u (i.val+1)) ∧
    pinVal (index g u i.val)=(decide (i.val=0) && activeGroup g && front u) ∧
    (i.val=2 → beamVal (index g u i.val)=false) ∧
    (i.val=4 → beamVal (index g u i.val)=(lit g && front u)) := by
  decide +kernel

theorem align : ∀u,landing u=src 0 u 1 := by decide +kernel
theorem sizeCmd : ∀g,(cmd g).length=15 := by decide +kernel

structure Panel (x : Row) (ys : List Nat) (g : Kind) (u : Data) : Prop where
  pin : x (-1)=(activeGroup g && front u)
  data : Held (release x) (rest g++ys) 20 (src g u 1)

variable {x : Row} {ys : List Nat} {u : Data} {g : Kind} {i : Nat}

theorem extract (h : Held x (unit g i++ys) 20 (src g u i)) (l : i<5) :
    Held x (seq (index g u i)++ys) 20 (spec (index g u i)).input := by
  rw [← (rows g u ⟨i,l⟩).1]
  exact h

theorem pass (h : Held x (unit g i++ys) 20 (src g u i)) (l : i<4) :
    Held (stepBy x 1) ys 20 (src g u (i+1)) := by
  have z := nextBlock (extract h (by omega))
  rw [(rows g u ⟨i,by omega⟩).2.1 l] at z
  exact z

theorem dark (h : Held x (unit g i++ys) 20 (src g u i)) (l : 0<i) (r : i<5) :
    film x (-1)=false := by
  rw [(contacts (extract h r)).1,(rows g u ⟨i,r⟩).2.2.1]
  simp [show i≠0 by omega]

theorem panel (h : Held x (cmd g++ys) 20 (src g u 0)) : Panel (film x) ys g u := by
  rw [cmd,List.append_assoc] at h
  constructor
  · rw [(contacts (extract h (by decide))).1,(rows g u ⟨0,by decide⟩).2.2.1]
    simp
  rw [toRelease]
  exact pass h (by decide)

theorem Door.panel (h : Door x (rest 0++ys) u) : Panel x ys 0 u := by
  refine ⟨h.pins.1,?_⟩
  rw [← align u]
  exact h.release

theorem door (h : Held x (cmd 0++ys) 20 (entry u)) :
    Door (film x) (rest 0++ys) u ∧ film x 4=status u := by
  rw [cmd,List.append_assoc] at h
  exact openGate (extract h (by decide))

theorem Panel.one (h : Panel x ys g u) :
    Held (release x) (unit g 1++(rem2 g++ys)) 20 (src g u 1) := by
  rw [← List.append_assoc]
  exact h.data

theorem Panel.two (h : Panel x ys g u) :
    Held (stepBy (release x) 1) (unit g 2++(rem3 g++ys)) 20 (src g u 2) := by
  rw [← List.append_assoc]
  exact pass h.one (by decide)

theorem Panel.three (h : Panel x ys g u) :
    Held (stepBy (release x) 2) (unit g 3++(unit g 4++ys)) 20 (src g u 3) := by
  rw [← List.append_assoc,show 2=1+1 by rfl,stepBy_add]
  exact pass h.two (by decide)

theorem Panel.four (h : Panel x ys g u) :
    Held (stepBy (release x) 3) (unit g 4++ys) 20 (src g u 4) := by
  rw [show 3=2+1 by rfl,stepBy_add]
  exact pass h.three (by decide)

theorem Panel.finish (h : Panel x ys g u) :
    Held (stepBy (release x) 4) ys 20 (dest g u) := by
  rw [show 4=3+1 by rfl,stepBy_add]
  exact nextBlock (extract h.four (by decide))

theorem advance (h : Held x (cmd g++ys) 20 (src g u 0)) :
    Held (stepBy x 5) ys 20 (dest g u) := by
  have a := (panel h).finish
  rw [toRelease,← stepBy_add] at a
  exact a

theorem Panel.flip (h : Panel x ys g u) (e : lit g=true) :
    Held (fire (Penta.Tern.frame x 4)) ys 20 (inside (invert u)) := by
  have z := extract h.four (by decide)
  rw [main _ _ e] at z
  have a := switch z
  rw [aligned] at a
  exact a

end Rule30.DrumPitch.Carry.Duplex.Socket
