import Rule30.CopperSoloColumn

/-! The listener has one bit of state and no priming mode. The first complete interval is cold, preventing a false indication from the initial pulse. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

def update (b : Bool) : Mark → Bool
  | .idle => b
  | .cold => false
  | .hot => true

def memory (f : Nat → Mark) : Nat → Bool
  | 0 => false
  | n+1 => update (memory f n) (f n)

def rings (f : Nat → Mark) (n : Nat) := memory f n && decide (f n=.hot)

private theorem rest (f : Nat → Mark) (i m : Nat) (e : ∀k,i≤k → k<i+m → f k=.idle) :
    memory f (i+m)=memory f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,memory,e _ (by omega) (by omega),update]
    exact ih fun k a b => e k a (by omega)

variable {x : Row} {D : Nat → Nat}

theorem initial (s : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) :
    memory (observations x (pin D)) (epoch D 0)=false := by
  have e := rest (observations x (pin D)) 0 (epoch D 0)
    (fun _ _ z => idle g (Track.Latch.Bell.pre s (by omega)))
  rw [Nat.zero_add] at e
  exact e

theorem between (s : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    memory (observations x (pin D)) (epoch D (i+1))=
      update (memory (observations x (pin D)) (epoch D i))
        (observations x (pin D) (epoch D i)) := by
  have e := Track.Latch.Bell.later s (i:=i)
  let n := epoch D (i+1)-(epoch D i+1)
  have l : epoch D i+1+n=epoch D (i+1) := by unfold n;omega
  have p := rest (observations x (pin D)) (epoch D i+1) n
    (fun _ h y => idle g (Track.Latch.Bell.vacant s h (by omega)))
  rw [l,memory] at p
  exact p

theorem verdict (s : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    rings (observations x (pin D)) (epoch D (i+2))=true ↔ Double D i := by
  rw [rings,between s g (i+1),observed s g i,observed s g (i+1),Double]
  split <;> split <;> simp_all [update]

theorem exact (s : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0))
    (a : TrackClock.gap D 0%7=1) (n : Nat) :
    rings (observations x (pin D)) n=true ↔ ∃i,n=epoch D (i+2) ∧ Double D i := by
  constructor
  · intro p
    have c : pin D n=true := by
      cases e : pin D n
      · rw [rings,idle g e] at p
        simp at p
      rfl
    obtain ⟨i,rfl⟩ := (Track.Latch.Bell.contact s _).mp c
    match i with
    | 0 => rw [rings,initial s g] at p;contradiction
    | 1 =>
      rw [rings,observed s g 0,a] at p
      simp at p
    | i+2 => exact ⟨i,rfl,(verdict s g i).mp p⟩
  rintro ⟨i,rfl,h⟩
  exact (verdict s g i).mpr h

end Rule30.Copper.Solo
