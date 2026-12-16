import Rule30.TrackPairReadLabel

/-! An arithmetic path from the strobe number. The table and all of
its constants are independent of the instance. All variable powers
in the address are shifts or powers of powers of two. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Serial (epoch start appointed scale width)
set_option Elab.async false
set_option maxHeartbeats 3000000

def choose (p : CTS.Program) (t first n x : Nat) : Int :=
  let q := panel p
  let e := epoch t
  let i := e-first
  if e<first then Serial.nilRay p else
  if t=start first then q.source else
  if i<size q (3*n) then
    match plan p n x with
    | none => Serial.nilRay p
    | some d =>
      if t=appointed e (d+height n*7) false ∨ t=appointed e (d+height n*3) true
      then Serial.offset q i else Serial.nilRay p
  else Serial.nilRay p

def ray (p : CTS.Program) (t : Nat) : Int :=
  let q := panel p
  let e := epoch t
  let n := (e/scale q).log2/4
  let a := width q n
  let b := e/a%2^n
  let m := 2^n+b
  let k := drop m
  choose p t (a*m) (n-k) (b/2^k)

def position (p : CTS.Program) (t : Nat) : Int := ray p t+↑((panel p).P*t)

def signal (p : CTS.Program) (x : Row) (t : Nat) :=
  run x ((panel p).P*t) (position p t)

theorem chooseCorrect (p : CTS.Program) (t : Nat) (z : Word) :
    choose p t (Serial.base (panel p) z) (Serial.proposal z).length (bits (Serial.proposal z))=
      Serial.select p t z (epoch t-Serial.base (panel p) z) := by
  let q := panel p
  let h := Serial.proposal z
  let i := epoch t-Serial.base q z
  let a := Serial.base q z
  have code : t=Serial.beginAt p z → epoch t=a := by
    rintro rfl
    exact Serial.startCode _
  by_cases c : epoch t<a
  · have b : t≠Serial.beginAt p z := fun v => Nat.ne_of_lt c (code v)
    have d : ¬(i<Serial.capacity q z ∧ Serial.ready p z ∧
        (t=Serial.day p z i false ∨ t=Serial.day p z i true)) := by
      rintro ⟨_,r,e⟩
      have j : a≤epoch t := by
        rcases e with e|e <;> rw [e,Serial.dayCode r] <;> exact Nat.le_add_right ..
      omega
    simp only [choose,Serial.select,if_neg b]
    rw [if_pos c,if_neg d]
  have e : Serial.slot q z i=epoch t := Nat.add_sub_of_le (Nat.le_of_not_gt c)
  have b (v : Bool) :
      Serial.day p z i v=appointed (epoch t) (delay h (written p h)+height h.length*
        (if v then 3 else 7)) v := by
    change appointed (Serial.slot q z i) _ v=_
    rw [e];rfl
  have f : (epoch t-Serial.base (panel p) z)=i := rfl
  change choose p t a h.length (bits h)=Serial.select p t z i
  simp only [choose,if_neg c,Serial.select,Serial.beginAt,Serial.capacity,Serial.ready,
    planCorrect,b,Bool.false_eq_true,if_false,if_true]
  unfold a q h i at *
  split <;> simp_all only [if_pos,if_neg]
  split <;> split <;> simp_all
  split
  · rename_i bad;have := bad.1;omega
  rfl

theorem rayCorrect (p : CTS.Program) (t : Nat) : ray p t=Serial.ray p t := by
  let q := panel p
  let n := (epoch t/scale q).log2/4
  let x := epoch t/width q n
  have l := (unpacked n x).1
  obtain ⟨u,v,w⟩ := fromLabel n x
  have b : width q n*(2^n+x%2^n)=Serial.base q (Serial.unpack n x) := by
    rw [Serial.base,l,u]
  simp only [ray]
  rw [b,v,w,chooseCorrect]
  rfl

theorem signalCorrect (p : CTS.Program) (x : Row) : signal p x=Serial.signal p x := by
  funext t
  rw [signal,position,rayCorrect]
  rfl

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ Serial.fires (signal Fixed.source X) t=true) ↔ Two.CM.Terminates p c := by
  simp only [signalCorrect]
  exact Serial.cm2 p c cut

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃t,cut<t ∧ Serial.fires (signal Twin.Fixed.program X) t=true) ↔ Two.CM.Terminates p c := by
  simp only [signalCorrect]
  exact Serial.twinCM p c cut

end Rule30.TrackPairRead.Wide
