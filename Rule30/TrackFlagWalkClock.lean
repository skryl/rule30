import Rule30.TrackFlagWalkResult

/-! Constant-operation arithmetic address for the one-way walk.
The variable packed words are considerably shorter than the clock.
The only nontrivial word operation beyond the arithmetic label and
the previous packed proposal check is a power-of-two shift. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial (width label proposal)
open Pulse (Word)
open Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 1900000

def check (p : CTS.Program) (e a n x : Nat) : Option (Nat × Nat) :=
  if e=a then (Wide.plan p n x).map (fun s => (s,height n)) else none

def offer (p : CTS.Program) (e : Nat) :=
  let e := ticket (panel p) e
  let q := panel p
  let n := (e/Serial.scale q).log2/4
  let a := width q n
  let b := e/a%2^n
  let m := 2^n+b
  let k := Wide.drop m
  check p e (a*m) (n-k) (b/2^k)

def address (p : CTS.Program) (t : Nat) : Int :=
  let e := epoch p t
  let r := offer p e
  let s := P p*phase e r
  let a := s-(if r.isSome then 5 else 4)
  let b := s-3
  let c := s+duration e
  let d := depth e-2+(if a≤t then 1 else 0)+(if b≤t then 1 else 0)+min 6 ((t+3-c)/3)
  ↑t-2-↑d

theorem checkCorrect (p : CTS.Program) (e : Nat) :
    let z := label (panel p) (ticket (panel p) e)
    check p (ticket (panel p) e) (Serial.base (panel p) z) (proposal z).length (Wide.bits (proposal z))=
      request p e := by
  simp only [check,Wide.planCorrect,request,valid,plan]
  by_cases g : ticket (panel p) e=Serial.base (panel p) (label (panel p) (ticket (panel p) e))
  · simp only [if_pos g,(show (ticket (panel p) e=Serial.base (panel p) (label (panel p) (ticket (panel p) e))) ↔ True from iff_true_intro g),true_and,if_true]
    split <;> rfl
  simp [g]

theorem offerCorrect (p : CTS.Program) (e : Nat) : offer p e=request p e := by
  let q := panel p
  let n := (ticket (panel p) e/Serial.scale q).log2/4
  let x := ticket (panel p) e/width q n
  have l := (Wide.unpacked n x).1
  obtain ⟨u,v,w⟩ := Wide.fromLabel n x
  have b : width q n*(2^n+x%2^n)=Serial.base q (Serial.unpack n x) := by
    rw [Serial.base,l,u]
  simp only [offer]
  rw [b,v,w]
  exact checkCorrect p e

theorem addressCorrect (p : CTS.Program) : address p=path p := by
  funext t
  have a : (request p (epoch p t)).isSome=true ↔ valid p (epoch p t) := by
    unfold request
    split <;> simp_all
  simp only [address,offerCorrect,a]
  rfl

theorem workspace (p : CTS.Program) (t k : Nat) :
    let n := (ticket (panel p) (epoch p t)/Serial.scale (panel p)).log2/4-k
    16*Wide.budget p n≤t.log2 := by
  have z := ticketLe (panel p) (epoch p t)
  have a := Wide.workspace p (ticket (panel p) (epoch p t)) _
    (Nat.sub_le ((ticket (panel p) (epoch p t)/Serial.scale (panel p)).log2/4) k)
  have b := Short.ascending (Nat.div_le_self t (P p))
  dsimp only
  unfold epoch at *
  omega

end Rule30.TrackFlag.Walk
