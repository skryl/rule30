import Rule30.TrackPairReadSingleReader

/-! Absolute position as an arithmetic function of time. No
observations, variable history loop or table of calibration bits.
The packed proposal is the same one used by the three-cell clock. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackFlag
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 2400000

def offset (p : CTS.Program) (e : Nat) :=
  let j := e
  let e := Walk.ticket (panel p) e
  let q := panel p
  let n := (e/Serial.scale q).log2/4
  let x := e/Serial.width q n
  let k := Wide.drop (2^n+x%2^n)
  Walk.focus j ((n-(n-k))%3)

def length (p : CTS.Program) (e : Nat) :=
  6*(e+1)+2*offset p e

def address (p : CTS.Program) (t : Nat) : Int :=
  let e := Walk.epoch p t
  let o := Walk.offer p e
  let s := P p*Walk.phase e o
  let m := length p e
  let k := 2*length p (e+1)-2*m
  let a := if o.isSome ∧ s-3≤t then 1 else 0
  let d := 2*m+min k (a+(t-(s+m+1)))
  ↑t-2-↑d

theorem offsetCorrect (p : CTS.Program) (e : Nat) : offset p e=phase p e := by
  let j := e
  let e := Walk.ticket (panel p) e
  let q := panel p
  let n := (e/Serial.scale q).log2/4
  let x := e/Serial.width q n
  have a := (Wide.unpacked n x).1
  obtain ⟨_,b,_⟩ := Wide.fromLabel n x
  change Walk.focus j ((n-(n-Wide.drop (2^n+x%2^n)))%3)=
    Walk.focus j (((Serial.unpack n x).length-(Serial.proposal (Serial.unpack n x)).length)%3)
  rw [b,a]

theorem addressCorrect (p : CTS.Program) : address p=path p := by
  funext t
  have a : (Walk.request p (Walk.epoch p t)).isSome=true ↔ Walk.valid p (Walk.epoch p t) := by
    unfold Walk.request
    split <;> simp_all
  simp only [address,Walk.offerCorrect,a,length,offsetCorrect]
  rfl

theorem bounded (p : CTS.Program) (t : Nat) :
    -36-↑(t.log2:Nat)≤address p t-↑t ∧ address p t-↑t≤ -14 := by
  have a := Short.ascending (Nat.div_le_self t (P p))
  have b := distance p (Walk.epoch p t)
  have c := small p (Walk.epoch p t)
  have d : 16*Walk.epoch p t≤t.log2 := by unfold Walk.epoch;omega
  have z : 12*(Walk.epoch p t+1)≤depth p (Walk.epoch p t) ∧
      depth p (Walk.epoch p t)≤12*(Walk.epoch p t+1)+8 := by unfold depth span;omega
  have z' : depth p (Walk.epoch p t+1)≤12*(Walk.epoch p t+2)+8 := by
    have := small p (Walk.epoch p t+1)
    unfold depth span
    omega
  rw [addressCorrect,path,level,amount]
  omega

theorem speedBound (p : CTS.Program) (t : Nat) :
    address p (t+1)=address p t ∨ address p (t+1)=address p t+1 := by
  rw [addressCorrect]
  exact speed p t

def sample (p : CTS.Program) (x : Row) (t : Nat) := run x t (address p t)

theorem equivalent (p : CTS.Program) (x : Row) (t : Nat) :
    Reader.hit (sample p x) t=true ↔ alarm (view p x) t := by
  rw [Reader.atTick,show sample p x=view p x by funext u;rw [sample,addressCorrect];rfl]

open DoubleRelay.Bobbin.Track

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ Reader.hit (sample Fixed.source x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [equivalent]
  exact cm2 p s cut

theorem twin (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ Reader.hit (sample Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [equivalent]
  exact twinCM p s cut

end Rule30.TrackPairRead.Single
