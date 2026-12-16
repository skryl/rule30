import Rule30.CopperOctaveSource

/-! The fifth phase in zero-based numbering selects a real 36-bit write on the live branch. The other branch instead reaches the repeating triple. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def pair (b : Bool) := Track.Latch.initial payload (Track.Latch.Pair.word b)
def target (b : Bool) (j : Nat) := iterateSource CTS.next (pair b) (109+j)
def weight (b : Bool) (j : Nat) := 2^j*(2*body (target b j).tape+5)
def begin (b : Bool) := if b then 272630021 else 1116695691523
def finish (b : Bool) := if b then 18735045369439191302 else 1116695691526

set_option maxHeartbeats 1500000 in
private theorem data :
    ∀ b : Bool, (target b 0).phase.val=5 ∧ (target b 0).tape.head?=some b ∧
      weight b 0=begin b ∧ weight b 1=finish b ∧
      (target b 1).tape=(target b 0).tape.tail++(if b then p.rules ⟨5,by decide⟩ else []) :=
  by decide +kernel

variable {h : Nat} (z : Fill h)

theorem arrival (b : Bool) (j : Nat) : now z b (K h+j)=target b j := by
  change iterateSource CTS.next (root z b) _=_
  rw [K,Nat.add_assoc,plus,(prepared z b).2]
  rfl

theorem writer (b : Bool) :
    (now z b (K h)).phase.val=5 ∧ (now z b (K h)).tape.head?=some b ∧
    (now z b (K h+1)).tape=(now z b (K h)).tape.tail++
      (if b then p.rules ⟨5,by decide⟩ else []) := by
  have a : now z b (K h)=target b 0 := arrival z b 0
  have d := data b
  rw [a,arrival]
  exact ⟨d.1,d.2.1,d.2.2.2.2⟩

theorem clockData (b : Bool) : weight b 0=begin b ∧ weight b 1=finish b :=
  ⟨(data b).2.2.1,(data b).2.2.2.1⟩

theorem stable : iterateSource CTS.next (root z false) (preludeCount h+200)=
    Track.Latch.seed payload := by
  rw [plus,(prepared z false).2,Track.Latch.Pair.latched]

theorem signature (j : Nat) :
    Triple (root z false) (preludeCount h+200+j) ↔ j%40=0 := by
  let m := preludeCount h+200
  change Triple (root z false) (m+j) ↔ _
  have a : iterateSource CTS.next (root z false) m=Track.Latch.seed payload := stable z
  rw [Triple,High,High,High,Nat.add_assoc m j,Nat.add_assoc m j 20,
    plus,plus _ m (j+10),plus _ m (j+20),a]
  exact Track.Latch.triple_iff payload _

theorem quiet (j : Nat) : ¬Triple (root z true) j :=
  Track.Latch.quiet payload _ (wide z) j

theorem answer (b : Bool) : (∃j,Triple (root z b) j) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(signature z 0).mpr rfl⟩ rfl
  exact iff_of_false (fun ⟨_,g⟩ => quiet z _ g) (by decide)

theorem recurring (b : Bool) :
    (∃i,∀j,Triple (root z b) (i+j) ↔ j%40=0) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,signature z⟩ rfl
  exact iff_of_false (fun ⟨_,f⟩ => quiet z _ ((f 0).mpr rfl)) (by decide)

end Rule30.Copper.Octave
