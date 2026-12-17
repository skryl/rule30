import Rule30.TrackFlagRecallResult

/-! A hybrid query using a single recent physical window.
Here the finite verifier receives the publicly scheduled payload
bits from the clock. Its first-row test still comes from Rule 30.
This interface is separate from the physical-payload receiver. -/
namespace Rule30.TrackPairRead.Recent
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate (signal matchAt stable)
open TrackFlag.Walk (epoch)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate.Shift (strobe)
open Solo (Stamp input view span)
open Recall (marker due emit base slot)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {t r i : Nat} {f g : Nat → Bool}

def query (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  let e := epoch p t
  if due p t then
    if marker p f e then emit p (fun j => some (signal j)) (base e) (slot e) else false
  else false

theorem same (a : Stamp p) (w : Word) (t : Nat) :
    let f := view p ((Queue.code p).row w)
    query p f t=Recall.query p f t := by
  let e := epoch p t
  dsimp only [query,Recall.query]
  by_cases d : due p t
  · rw [if_pos d,if_pos d]
    obtain ⟨b,l,_⟩ := Recall.location d.1
    split
    · rename_i h
      have m := (Recall.detects a w e).mp h
      have u : TrackFlag.Slate.ask (base e)=Queue.body w :=
        (stable b l).2.2.2.1.symm.trans (by rw [Recall.index];exact m.2)
      apply Recall.localEmit
      intro j k
      have z := stable b (i:=j) (by omega)
      rw [Recall.delivered a,if_pos (show matchAt _ _ _ from ⟨z.1,z.2.2.2.1.trans u⟩)]
    rename_i h
    rw [emit,Recall.index,Recall.trial,if_neg h]
    rfl
  rw [if_neg d,if_neg d]

theorem atTick (a : Stamp p) (w : Word) (t : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    query p f t=Solo.hit p f t := by
  have q : input (strobe p)=view p := by funext x j;rw [input,Solo.addressCorrect];rfl
  dsimp only
  rw [←Recall.atTick a,q]
  exact same a w t

def visits (p : CTS.Program) (t : Nat) :=
  let e := epoch p t
  if due p t then (List.range (span e+8)).map (date p e-4+·) else []

theorem factors (h : ∀i,i∈visits p t → f i=g i) : query p f t=query p g t := by
  dsimp only [query]
  split
  · rename_i d
    let e := epoch p t
    have y (j : Nat) (l : j≤span e+7) :
        Fresh.fromTick f (date p e-4) j=Fresh.fromTick g (date p e-4) j := by
      apply h
      dsimp only [visits]
      rw [if_pos d]
      unfold e at l
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
    rw [marker,marker,Single.Reader.hit,Single.Reader.hit,
      Recall.sameMarker (i:=span e+7) (fun j l => y j (by omega)),y _ (Nat.le_refl _)]
  rfl

theorem interval (h : i∈visits p t) :
    due p t ∧ t≤i+3*t.log2/8+12 ∧ i+3≤t := by
  dsimp only [visits] at h
  split at h
  · rename_i d
    obtain ⟨j,l,f⟩ := List.mem_map.mp h
    rw [List.mem_range] at l
    have g := Recall.duration d
    have m := Solo.room p (epoch p t)
    have z := d.2.2
    refine ⟨d,?_⟩
    unfold Solo.finish span at *
    omega
  contradiction

theorem budget (p : CTS.Program) (t : Nat) :
    (visits p t).length≤3*t.log2/8+10 := by
  dsimp only [visits]
  split
  · rename_i d
    have h := Recall.duration d
    rw [List.length_map,List.length_range,span]
    omega
  exact Nat.zero_le _

end Rule30.TrackPairRead.Recent
