import Rule30.CopperLoomEncoding

/-! The late moving comparison bit. Detecting the alarm never requires watching this moving probe. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open Queue.Flare.Drift.Meet (localRow pointValue after trial point changedRow endTime)
open Bell.Crest.Scan.Relay (Contact)
variable {x : Row} {p i q j : Nat} {a b : Bool}

theorem traveling (h : Pad x (station p) true true) (l : 0<i) (e : p=q+i) :
    Cut.PulseAt (localRow x q i) 9 true := by
  have u := h.send (c:=false) rfl rfl
  rw [change,if_neg (by decide),←run_add] at u
  have z := u.flight (22*i-1)
  rw [←run_add,show 10+23+26*(22*i-1)=572*i+7 by omega,
    show base (station p)-13*↑(22*i-1:Nat)=9+Drift.Meet.offset q i by
      unfold base station Drift.Meet.offset;omega,
    decide_eq_true (by omega : (22*i-1)%2=1),Bool.false_xor] at z
  rw [localRow,Cut.PulseAt,slideWord]
  refine ⟨?_,z.2⟩
  intro j g
  rw [slide,z.1 _ (by omega)]
  congr 1;omega

theorem waiting (h : Pad x (station p) a b) (d : (a || b)=true) (v : (a && b)=false)
    (l : 0<i) (e : p=q+i) : Contact (localRow x q i) true := by
  apply Drift.Meet.field
  intro z f
  have a := h.secure (c:=false) d (by rw [output,v];rfl)
    (j:=z+Drift.Meet.offset q i) (by unfold base station Drift.Meet.offset;omega)
    (572*i-9)
  rw [change,if_neg (by decide),←run_add,show 10+(6+(572*i-9))=572*i+7 by omega] at a
  rw [localRow,slide,a]
  exact same (by unfold Drift.Meet.offset;omega)

theorem respond (h : Pad x (station p) true true) (l : 0<i) (e : p=q+i) :
    Lyre.record x q i=150 ∧ pointValue x q i=true ∧ Quiet (after x q i) := by
  have g := traveling h l e
  have r := Lyre.pulse g
  rw [localRow,slideRun,←run_add,slideWord,show 7+Drift.Meet.offset q i=point q i-1 by
    unfold point;omega] at r
  refine ⟨r,Drift.Meet.pin (Cut.contact g),?_⟩
  intro t
  by_cases b : t<trial i
  · have z := h.on (c:=false) (by unfold station;omega) rfl rfl
    rw [direct] at z
    rw [after,splice,if_pos b]
    exact z.1 _ (by unfold deadline station;unfold trial at b;omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  exact Drift.Meet.lock g t

theorem withhold (h : Pad x (station p) a b) (d : (a || b)=true) (v : (a && b)=false)
    (l : 0<i) (e : p=q+i) :
    Lyre.record x q i=124 ∧ pointValue x q i=false ∧ Hit (after x q i) (endTime p) := by
  have z := h.off (c:=false) (by unfold station;omega) d (by rw [output,v];rfl)
  rw [direct] at z
  have g := waiting h d v l e
  refine ⟨?_,Drift.Meet.pin g,by rw [e];exact Drift.Meet.force g (fun t _ => z t)⟩
  apply Cut.packedWord (z:=124)
  intro m f
  have r := h.secure (c:=false) d (by rw [output,v];rfl)
    (j:=point q i-1+↑m) (by unfold base station point Drift.Meet.offset;omega)
    (572*i-5)
  rw [change,if_neg (by decide),←run_add,show 10+(6+(572*i-5))=trial i by unfold trial;omega] at r
  rw [r,same (j:=58+↑m) (by unfold point Drift.Meet.offset;omega)]
  exact (by decide +kernel : ∀u : Fin 8,(124:Nat).testBit u.val=bit (58+↑u.val)) ⟨m,f⟩

end Rule30.Copper.Loom
