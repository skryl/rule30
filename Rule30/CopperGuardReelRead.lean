import Rule30.CopperGuardReelClock

/-! The complete physical state and the two ranked operands at
the scheduled Fuse command. The same clock parses every live step. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)
open Queue.Fast (Clock Top)
open DoubleTape (Returns)
open Fuse (count epoch strobe current payload)
open Queue.Binary (age parse)
open Queue.Flare.Focus.Path (live)
variable (n : Nat) (a b : Bool)

theorem position {i : Int} {j : Nat}
    (h : Rightmost (frame ((layout n).board a b) (128*2^j)) ((layout n).board a b) i) :
    (sender n a b).tap j+↑(tick n)=i := by
  have x : (sender n a b).x=seed n a b := by simp only [sender,Coupler.FixedPair.scaled,unit]
  have p : (sender n a b).P=128*(5*Dart.factor true n b) := by
    simp only [sender,Coupler.FixedPair.scaled,unit]
  have f := ((sender n a b).change j).after (tick n)
  rw [Clock.row,x,p,seed,tick,Fuse.shifted,Socket.installed,Nat.mul_comm 128,Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (Dart.odd true n b))

theorem ranks :
    let c := sender n a b
    c.tap (count n+1)+↑(tick n)=(layout n).upper ∧
    c.tap (count n+2)+↑(tick n)=(layout n).lower a := by
  have h := (layout n).rays a b
  refine ⟨position n a b h.1,position n a b ?_⟩
  rw [Nat.pow_succ 2 (count n+1),←Nat.mul_assoc,Nat.mul_two]
  exact h.2

theorem physical (k : Nat) (i : Int) :
    (sender n a b).row (strobe n a b k) i=
      run (seed n a b) (Dart.time true n a b k) (i+↑(Dart.time true n a b k)) := by
  simp only [Clock.row,sender,Coupler.FixedPair.scaled,unit,frame,Dart.time,Dart.stride]

theorem values :
    let c := sender n a b
    let y := c.row (epoch n b)
    y (c.tap (count n+1))=a ∧ y (c.tap (count n+2))=(!b) := by
  dsimp only
  rw [←Fuse.common n a b,physical,physical,Dart.launched,←command n b,(ranks n a b).1,
    (ranks n a b).2]
  exact (layout n).pins a b

theorem advance (i : Nat) (l : live Flag.program (Fuse.input n a b) (i+1)) :
    let c := sender n a b
    let t := strobe n a b i
    let s := current n a b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃k,0<k ∧ (∀d,Queue.Binary.Move c Flag.shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n a b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (loaded n a b) rfl l
  rw [show (Queue.Fast.raw Flag.program).length=18 by decide,
    show Queue.Fast.shape Flag.program=Flag.shape by decide] at z
  exact z

theorem joint :
    let c := sender n a b
    let y := c.row (epoch n b)
    parse c 18 y (count n) (payload n a b)=true ∧
    (∃v,parse c 18 y (count n) (a::b::v)=true) ∧
    (Flag.Contains c y ↔ Duo.active a b) ∧
    y (c.tap (count n+1))=a ∧ y (c.tap (count n+2))=(!b) := by
  have h := advance n a b _ (Fuse.lives n a b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [Fuse.common] at h
  have y := h.2.1
  rw [Fuse.generated] at y
  obtain ⟨v,g⟩ := Fuse.generatedPair n a b
  exact ⟨y,⟨v,by rw [←g];exact y⟩,(Flag.decoded h.1).2.symm.trans (Fuse.marked _ _ _),
    values n a b⟩

end Rule30.Copper.GuardReel
