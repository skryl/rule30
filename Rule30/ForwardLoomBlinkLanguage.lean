import Rule30.ForwardLoomBlinkSignal

/-! Exact stationary recognition for the entire promise.
The physical word is shared by the evolving Queue and alarm. -/
namespace Rule30.SparseTag.Ratio.Blink
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Dial (Word)
open ForwardLoom.Scale (detector)
open Focus.Path (elapsed state)

variable (n : Nat) {w : Bits}

theorem correct (h : Word n w) :
    detector.eventually (code.row w) ↔ Reaches (CTS.initial program w) := by
  rw [encoded n _ (Dial.sizeOf n h),result]
  rcases h with h|⟨m,e,h⟩
  · rw [h,on,Ratio.source]
  rw [h,off n e]
  exact iff_of_false Bool.false_ne_true (Dial.no n m)

theorem observer (h : Word n w) :
    let c := clock n (launch 0 w)
    code.row w=c.x ∧ c.E=launch 0 w ∧ c.Loaded program ∧
    (detector.eventually c.x ↔ ∃j,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 j 0) := by
  have g := encoded n w (Dial.sizeOf n h)
  refine ⟨g,rfl,loaded n _,?_⟩
  rw [←g,correct n h]
  exact (clock n _).rawObserver (p:=target) (w:=w) (loaded n _) rfl

theorem inseparable {L : Bits → Prop} (d : Nat)
    (h : ∀m,2^d∣m+1 → ∀v,Word m v → (L v ↔ detector.eventually (code.row v))) :
    ¬regular L := by
  apply Dial.inseparable d
  intro m l v u
  rw [h m l _ u,correct m u,Dial.correct m u]

def stamp (w : Bits) (i : Nat) := (clock n (launch 0 w)).P*elapsed program w i

theorem wait (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let c := clock n (launch 0 w)
    let u := elapsed program w i
    let s := state program w i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀k,c.RawMove (Rotor.Front.Pair.Compass.Queue.Fast.shape program) (c.row u) k ↔ k=t) ∧
        u+t=elapsed program w (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded n _) rfl h

theorem terminal : stamp n (raw n true) (index n)=ticks n := by
  rw [stamp,←ageEq,period,ticks]

end Rule30.SparseTag.Ratio.Blink
