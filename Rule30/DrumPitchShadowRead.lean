import Rule30.DrumPitchShadowOrbit

/-! Literal positions of the input, carry and shadow bit. Every active sample and every suppressed sample is read on the same unmodified orbit. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def cell (k : Nat) := -4-18*(k:Int)
def hidden (x : Row) (k : Nat) := run x (39*k) (cell k)

theorem marker (x : Row) (k : Nat) : stage x k 8=hidden x k := by
  rw [stage,hidden,cell]
  congr 1

theorem tokenPhase {x : Row} {s : Mark} {y : Bool} (h : Has x 0 20 (token y s)) :
    phaseAt x (Tern.phase (dueQ y s)) := by
  intro i l
  rw [← (cells y s).2.2 ⟨i,l⟩,h _ (by change 12+i<20;omega)]
  congr 1
  change (0:Int)+↑(12+i:Nat)=12+↑i
  omega

variable (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (j : Nat)

theorem arrival :
    Tern.pin (row p w n q b tail) (beginAt n w j)=(state p q b j).2 := by
  rw [← pinAt]
  exact ((epoch p w n q b tail j).entrance.data 11 (by decide)).symm.trans (feedBit ..)

theorem restored :
    Tern.holds (row p w n q b tail) (beginAt n w j) (Tern.phase (state p q b j).1) :=
  (display ..).mpr (phaseIn (b:=(state p q b j).2) (epoch p w n q b tail j).entrance.data)

theorem emits (k : Nat) (l : k≤n) (r : Bool) :
    Tern.lamp (row p w n q b tail) (issueAt n w j k r)=bit r (state p q b j).1 (state p q b j).2 := by
  obtain ⟨ys,g⟩ := (epoch p w n q b tail j).before
  rw [← probeAt,issueAt,stage_add]
  exact showLamp l g r

theorem activePin (i : Nat) (l : i<5*(n+1)) :
    Tern.pin (row p w n q b tail) (beginAt n w j+i)=(if i=0 then (state p q b j).2 else false) := by
  obtain ⟨ys,g⟩ := (epoch p w n q b tail j).before
  rw [← pinAt,stage_add]
  exact (within (s:=Tern.phase (state p q b j).1) (b:=(state p q b j).2) g l).1

theorem waiting (u : Nat) (h : u≤w j) :
    let x := row p w n q b tail
    let m := waitingAt n w j u
    Tern.pin x m=false ∧ hidden x m=(state p q b (j+1)).2 ∧
    Tern.holds x m (Tern.phase (state p q b (j+1)).1) ∧
    (∀i,i<5*(n+2) → Tern.pin x (m+i)=false) ∧
    (∀k,k<n+2 → ∀r,Tern.lamp x (m+(5*k+col r))=false) := by
  have a := (epoch p w n q b tail j).waiting h
  rw [← stage_add] at a
  have z := quiet a
  have v := (a.data 8 (by decide)).symm.trans (cells ..).1
  have d := (a.data 11 (by decide)).symm.trans (cells ..).2.1
  have c := tokenPhase a.data
  rw [show (0:Int)+↑(8:Nat)=8 by decide,marker,(stored ..).2] at v
  rw [show (0:Int)+↑(11:Nat)=11 by decide,pinAt] at d
  rw [(stored ..).1,← display] at c
  refine ⟨d,v,c,?_,?_⟩
  · intro i l
    rw [← pinAt,stage_add]
    exact z.1 _ l
  intro k l r
  rw [← probeAt,stage_add]
  exact z.2 _ l r

theorem link (k : Nat) (l : k≤n) :
    let x := row p w n q b tail
    let m := issueAt n w j k (p j).1
    Tern.pin x (beginAt n w (j+1))=Tern.lamp x m ∧
    ∀u,u≤w j → hidden x (waitingAt n w j u)=Tern.lamp x m := by
  dsimp only
  rw [arrival,emits _ _ _ _ _ _ _ _ l]
  exact ⟨rfl,fun u h => (waiting p w n q b tail j u h).2.1⟩

end Rule30.DrumPitch.Carry.Shadow
