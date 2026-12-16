import Rule30.TrackLyricWestGeneral
import Rule30.TrackLyricWestCM2

/-! Same fixed panel and reader on two short inputs. Input 1 ends
after two commands. Input 11 alternates phase-one 10 with phase-zero
010 after the first command, so the reader stays silent forever. -/
namespace Rule30.TrackLyric.West.Example
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

def p : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false] else [true,false]⟩
def x := (Queue.code p).row [true]
def y := (Queue.code p).row [true,true]
def state := CTS.initial p [true,true]
def second := CTS.next state
def third := CTS.next second

theorem same : period p=16384 := by
  change Tally.period (Queue.data p).length*2^4=16384
  have a : Queue.width p=5 := by
    change max (Nat.log2 2) (max (Nat.log2 19) 0)+1=5
    simp [Nat.log2];decide
  rw [Queue.length,a]
  rfl

theorem finite : Halts CTS.next CTS.halted (CTS.initial p [true]) := ⟨2,rfl⟩

theorem cyclic (k : Nat) :
    let s := iterateSource CTS.next state k
    s=state ∨ s=second ∨ s=third := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [DoubleRelay.Bobbin.Track.iter_next]
    rcases ih with h|h|h
    · rw [h];exact .inr (.inl rfl)
    · rw [h];exact .inr (.inr rfl)
    rw [h];exact .inr (.inl rfl)

theorem forever : ¬Halts CTS.next CTS.halted state := by
  rintro ⟨k,h⟩
  rcases cyclic k with a|a|a <;> rw [a] at h <;> contradiction

theorem yes : ∃t,Slots.rings p (Slots.signal p x) t ∧ run x t (Slots.path p t)=true ∧
    ∀s,Slots.rings p (Slots.signal p x) s → s=t :=
  Slots.uniqueHigh p x ((Slots.all p [] (by decide)).mpr finite)

theorem no (t : Nat) : ¬Slots.rings p (Slots.signal p y) t :=
  fun h => forever ((Slots.all p [true] (by decide)).mp ⟨t,h⟩)

end Rule30.TrackLyric.West.Example
