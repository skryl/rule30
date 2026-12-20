import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeRun

/-!
Single-site diagnostics at any visit of the live circuit.
A change on 79 selects the other feedback law. A change on
the current high digit selects the next write to separate storage.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 9500
set_option maxHeartbeats 4500000

def below (q : Bool) : Block := (64,if q then 0x7b15821766f36312 else 0x17897243cfe2be12)

theorem route : ∀b u q,
    covers (core b u q) (below q) ∧ covers (core b u q) (lower b q) ∧
    covers (scan (extend (below q) b) 180) (lower b q) := by decide +kernel

variable {x : Row} {t k : Nat} {b u q : Bool}

theorem At.switch (h : At x t b u q) (v : Bool) :
    let y := alter x t 79 v
    ∃r,At y 180 v r q := by
  let y := alter x t 79 v
  have f : Rhythm y 0 := h.clock.edit (by decide) v
  have a := (h.data.narrow (route b u q).1).replaceEnd v
  have g := (f.run a 180).narrow (route v u q).2.2
  exact ⟨_,f.later (k:=180) (by decide),g.extend⟩

theorem At.rewrite (h : At x t b u q) (v : Bool) :
    At (alter x t (command b) v) 0 b v q := by
  have p := (h.data.narrow (route b u q).2.1).replaceEnd v
  rw [show (15:Int)+↑(lower b q).1=command b by cases b<;>cases q<;>rfl] at p
  exact ⟨h.clock.edit (by cases b<;>decide) v,p⟩

theorem At.written (h : At x t false u q) (v : Bool) :
    let y := Guard.trial x t (135-↑t) v
    y (135-↑t)=v ∧ (∀i:Int,i≠135-↑t → y i=Rule30.run x t i) ∧
    Rule30.run y 4008 (211-↑(t+4008:Nat))=v ∧
    (Rule30.run y 4008 (1720-↑(t+4008:Nat)) ^^ Rule30.run y 4011 (1720-↑(t+4011:Nat)))=
      (q || v) := by
  have z := (h.rewrite v).response
  have a := z.2.2 rfl
  have r := z.1
  simp only [command,Bool.false_eq_true,if_false,Nat.zero_add,location] at r a
  refine ⟨if_pos rfl,fun _ p=>if_neg p,r,?_⟩
  rw [a]
  simp [Bool.xor_assoc]

theorem At.test (h : At x t false u false) (v : Bool) :
    let y := Guard.trial x t (135-↑t) v
    (Rule30.run y 4008 (1720-↑(t+4008:Nat)) ^^ Rule30.run y 4011 (1720-↑(t+4011:Nat)))=v :=
  (h.written v).2.2.2.trans (by simp)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
