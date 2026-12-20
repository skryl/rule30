import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeSwitch

/-!
An equal-width eight-way starting-state choice for the active
three-digit register. All programs have the same 69-instruction
opening. A final 114-pulse packet selects the requested digits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Rule30.Transit.West
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000

def alternate (u q : Bool) := Register.pulses (match u,q with
  | false,false => "013332332221032313222110221032300122201113320113012220111332011313222111020113001322211102011300013021212330111122"
  | true,false  => "012221110201130013321233110201131333323333201130013332333320113001222110221032301333323322210323031122221020331122"
  | false,true  => "012221102210323013333233222103231322211102011300012331113120113001222110221032300122201113320113200333001221011312"
  | true,true   => "012221102210323013222110221032301333323322210323012221023121032313222111020113001332132231103230230030301230223012")

def opening := Gates.script (List.replicate 69 (false,12))
def load (e u q : Bool) :=
  opening ++ if e==(q && !u) then pulses u q else alternate u q

def outgoing (b e u q : Bool) := (load e u q).foldl send (15,Gates.acc (!b))

def Loader (x : Row) (b e u q : Bool) := Prepared x (load e u q) (15,Gates.acc (!b))

theorem size (e u q : Bool) : (load e u q).length=1218 := by
  rw [load,List.length_append,opening,Gates.length,List.length_replicate]
  cases e<;>cases u<;>cases q<;>decide +kernel

theorem launchCheck : ∀b e u q,
    let z := outgoing b e u q
    covers z (14,0x5a9) ∧ covers (scan (fringe z) 402) (core b u q) := by
  decide +kernel

variable {x : Row} {t : Nat} {b e u q : Bool}

theorem Loader.post (h : Loader (ray x t) b e u q) :
    Prepared (ray x (t+1218)) [] (outgoing b e u q) := by
  have z := Prepared.run h
  rwa [size,←Carrier.add] at z

theorem Loader.ready (h : Loader (ray x t) b e u q) :
    Rhythm x (t+1218) ∧ Known (ray x (t+1218)) (fringe (outgoing b e u q)) := by
  have a := h.post
  have l0 : Carrier.Agree 14 (ray x (t+1218)) wall := by
    intro j l
    by_cases z : j≤0
    · exact a.prior j z
    obtain ⟨m,d⟩ := (launchCheck b e u q).1
    have g : ∀i:Fin 14,(0x5a9:Nat).testBit i.val=wall (1+↑i.val) := by decide +kernel
    have f := g ⟨(j-1).toNat,by omega⟩
    dsimp only at d m f
    rw [←d,Nat.testBit_mod_two_pow,decide_eq_true (show (j-1).toNat<14 by omega),
      Bool.true_and,a.value _ (by omega),show (1:Int)+↑(j-1).toNat=j by omega] at f
    exact f
  constructor
  · have f : ∀n:Fin 3,∀i:Fin 2,(wireBit n.val).testBit i.val=
        wall (13+↑i.val+12*↑n.val) := by decide +kernel
    intro k i l
    rw [Carrier.add,l0.after k _ (by omega),move]
    exact (f ⟨k%3,by omega⟩ ⟨i,l⟩).trans (period _ _ (by dsimp only;omega))
  intro i l
  dsimp only [fringe] at l ⊢
  rw [Nat.testBit_shiftRight,a.value _ (by omega),show (1:Int)+↑(14+i:Nat)=15+↑i by omega]

theorem Loader.active (h : Loader (ray x t) b e u q) : At x (t+1620) b u q := by
  rw [show t+1620=t+1218+402 by omega]
  obtain ⟨f,g⟩ := h.ready
  exact ⟨f.later (by decide),(f.run g 402).narrow (launchCheck b e u q).2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
