import Rule30.TrackSeedBoot

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

/-- In the previous installation the warm pair was always the
same master orbit at a later or earlier time. -/
theorem nested {u v : Word} (l : epoch u≤epoch v) :
    run (TrackCable.source u) (epoch v-epoch u)=TrackCable.source v := by
  have e (w : Word) : TrackCable.source w=fun i =>
      run TrackBeacon.pair (epoch w) (i+(-1)) := by
    funext i;rw [TrackCable.source,Int.sub_eq_add_neg]
  rw [e,e]
  funext i
  rw [shifted,←run_add,Nat.add_sub_of_le l]

def Ever (P : Row → Prop) (x : Row) := ∃t,P (run x t)

theorem downward (P : Row → Prop) {u v : Word} (l : epoch u≤epoch v)
    (g : Ever P (TrackCable.source v)) : Ever P (TrackCable.source u) := by
  obtain ⟨t,y⟩ := g
  exact ⟨epoch v-epoch u+t,by rw [run_add,nested l];exact y⟩

def loop : CTS.Program := ⟨1,by decide,fun _ => [true]⟩

theorem ongoing : ¬Halts CTS.next CTS.halted (CTS.initial loop [true]) := by
  have f (n : Nat) : iterateSource CTS.next (CTS.initial loop [true]) n=CTS.initial loop [true] := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rintro ⟨n,y⟩
  rw [f] at y
  cases y

/-- Even one append-one table is enough to refute a raw event
detector on the old, unassisted warm-pair rows. -/
theorem impossible (P : Row → Prop)
    (g : ∀u : Word,u≠[] → (Ever P (TrackCable.source u) ↔
      Halts CTS.next CTS.halted (CTS.initial loop u))) : False := by
  have v : Halts CTS.next CTS.halted (CTS.initial loop [false,false]) := ⟨2,rfl⟩
  have y := (g _ (by decide : [false,false]≠[])).mpr v
  exact ongoing ((g _ (by decide : [true]≠[])).mp (downward _ (by decide) y))

end Rule30.TrackSeed
