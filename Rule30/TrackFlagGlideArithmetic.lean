import Rule30.TrackFlagGlideRawListen
import Rule30.TrackPairReadBudget

/-! Arithmetic paths. The arithmetic label calculation and the packed
proposal check are the PairRead ones. In place of a choice between
rays take a maximum of three numeric ramps. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Ramp := Nat → Nat → Nat → Nat

def ramps (p : CTS.Program) (r : Ramp) (e t : Nat) (z : Word) :=
  let a := base (panel p) z
  let i := e-a
  max (if e=a then r (P p*beginAt p z) 0 t else 0)
    (if a≤e ∧ i<capacity (panel p) z ∧ ready p z then
      max (r (P p*day p z i false) (i+1) t)
        (r (P p*day p z i true) (i+1) t)
    else 0)

def schedule (p : CTS.Program) (r : Ramp) (e t a n x : Nat) :=
  let i := e-a
  max (if e=a then r (P p*start a) 0 t else 0)
    (if a≤e ∧ i<size (panel p) (3*n) then
      match Wide.plan p n x with
      | none => 0
      | some d =>
        max (r (P p*appointed e (d+height n*7) false) (i+1) t)
          (r (P p*appointed e (d+height n*3) true) (i+1) t)
    else 0)

def calculate (p : CTS.Program) (r : Ramp) (e t : Nat) :=
  let q := panel p
  let n := (e/scale q).log2/4
  let a := width q n
  let b := e/a%2^n
  let m := 2^n+b
  let k := Wide.drop m
  schedule p r e t (a*m) (n-k) (b/2^k)

def address (p : CTS.Program) (t : Nat) : Int :=
  ↑t-↑(calculate p excursion (block p t) t)

def Raw.address (p : CTS.Program) (t : Nat) : Int :=
  Queue.stop p+1+↑t-↑(calculate p (Raw.pulse p) (Raw.slotAt p t) t)

theorem scheduleCorrect (p : CTS.Program) (r : Ramp) (e t : Nat) (z : Word) :
    schedule p r e t (base (panel p) z) (proposal z).length (Wide.bits (proposal z))=
      ramps p r e t z := by
  by_cases g : base (panel p) z≤e
  · have v : slot (panel p) z (e-base (panel p) z)=e := Nat.add_sub_of_le g
    simp only [schedule,Wide.planCorrect,ramps,beginAt,capacity,day,v,date,Serial.ready,
      Bool.false_eq_true,if_false,if_true,g,true_and]
    by_cases j : e-base (panel p) z < size (panel p) (3*(proposal z).length)
    · by_cases l : (written p (proposal z)).length≤(proposal z).length <;> simp [j,l]
    simp [j]
  simp only [schedule,ramps,beginAt,g,false_and,if_false]

theorem calculateCorrect (p : CTS.Program) (r : Ramp) (e t : Nat) :
    calculate p r e t=ramps p r e t (label (panel p) e) := by
  let q := panel p
  let n := (e/scale q).log2/4
  let x := e/width q n
  have l := (Wide.unpacked n x).1
  obtain ⟨u,v,w⟩ := Wide.fromLabel n x
  have b : width q n*(2^n+x%2^n)=base q (unpack n x) := by
    rw [Serial.base,l,u]
  simp only [calculate]
  rw [b,v,w,scheduleCorrect]
  rfl

theorem addressCorrect (p : CTS.Program) : address p=path p := by
  funext t
  rw [address,calculateCorrect,path,show (panel p).source+2=(0:Int) by rfl,Int.zero_add]
  rfl

theorem Raw.addressCorrect (p : CTS.Program) : Raw.address p=Raw.path p := by
  funext t
  rw [Raw.address,calculateCorrect]
  rfl

theorem Raw.workspace (p : CTS.Program) (t k : Nat) :
    let n := (Raw.slotAt p t/scale (panel p)).log2/4-k
    2*Wide.budget p n≤(t+Raw.gap p).log2 :=
  Wide.atOrdinaryTime p (t+Raw.gap p) k

end Rule30.TrackFlag.Glide
