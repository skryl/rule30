import Rule30.TrackLyricLift
import Rule30.TrackLyricGrid
import Rule30.Locality

/-! Any fixed-width right-moving readout without an input-dependent
boot misses opposite answers, even with infinite time, exact tape
length and arbitrary postprocessing. The work word is fixed here. -/
namespace Rule30.TrackLyric.Lift
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Track.Latch.Pair (word)
open Sender (install mounted atSite origin)
set_option Elab.async false
set_option maxHeartbeats 550000

def band (y : Word) (d : Nat) (u : Word) (t i : Nat) :=
  run ((install (fun _ => y)).row u) t (origin u.length y.length+t-d+i)

theorem joint (u v z y : Word) (d : Nat) (e : u.length=v.length)
    (w : d≤2*z.length+y.length+1) : band y d (u++z)=band y d (v++z) := by
  funext t i
  unfold band origin
  rw [List.length_append,List.length_append,e]
  apply light_cone
  intro j a _
  have l : 8≤j := by omega
  rw [atSite (mounted (fun _ => y) (u++z)) j l,atSite (mounted (fun _ => y) (v++z)) j l]
  unfold Sender.cell TrackDuet.pad
  rw [List.length_append,List.length_append,
    List.getElem?_append_right (by omega : u.length≤((j-8).toNat-4)/2),
    List.getElem?_append_right (by omega : v.length≤((j-8).toNat-4)/2),e]

def left (h : Nat) (b : Bool) := Weave.input (grow h [false,false,b])
def right (h : Nat) := Weave.input (grow h [false,false])

theorem splitTape (h : Nat) (b : Bool) : tape h b=left h b++right h := by
  rw [tape,show word b=[false,false,b]++[false,false] by rfl,append,
    Weave.input,List.flatMap_append]
  rfl

theorem length (h : Nat) (b : Bool) : (tape h b).length=40*2^h := by
  rw [tape,Weave.length,size,show (word b).length=5 by rfl]
  omega

theorem same (h d : Nat) (y : Word) (w : d≤32*2^h+y.length+1) :
    band y d (tape h false)=band y d (tape h true) := by
  rw [splitTape,splitTape]
  apply joint
  · rw [left,left,Weave.length,Weave.length,size,size];rfl
  rw [right,Weave.length,size,show [false,false].length=2 by rfl]
  omega

/-- Even an arbitrary functional of the complete strip and length fails
on the two outcomes of this one editable eight-rule table. -/
theorem noReader (y : Word) (d : Nat) (test : Nat → (Nat → Nat → Bool) → Prop) :
    ¬∀u : Word,u≠[] →
      (test u.length (band y d u) ↔ ∃k,(line program u k).length≤10) := by
  intro r
  have e (b : Bool) : tape d b≠[] := by
    intro g
    have l := length d b
    have := Nat.two_pow_pos d
    rw [g,List.length_nil] at l
    omega
  have a := (r _ (e false)).mpr ⟨200*2^d+40*0,by rw [positive];decide⟩
  have := Nat.lt_two_pow_self (n:=d)
  rw [length,same d d y (by omega),←length d true] at a
  obtain ⟨j,b⟩ := (r _ (e true)).mp a
  have := negative d j
  omega

end Rule30.TrackLyric.Lift
