import Rule30.CopperDartPath
import Rule30.CouplerRankMotion

/-! A single head edit rejects all old-head parses. Moving the same clock to
collision shows any compatible two-symbol parse flips the second symbol
under a lower-tap edit and preserves the head. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
open Queue.Binary (parse)
variable (sync : Bool) (n : Nat) (a b : Bool)

theorem erasedHead (j : Nat) (w : Word) :
    let s := layout sync n b
    let y := s.takeoff a b (!a)
    let z := fun i : Int => y (i+↑(tick sync n b))
    ¬parse (sender sync n a b) 18 z j (a::w)=true := by
  let c := sender sync n a b
  let s := layout sync n b
  obtain ⟨v,h⟩ := Fuse.generatedPair n a b
  have e : c.E+epoch n b=age (count n) (payload n a b) := Fuse.rawAge n a b
  rw [h] at e
  dsimp only
  apply Queue.Binary.noHead e
  have m : c.tap (count n+1)+↑(tick sync n b)=s.upper a := (ranks sync n a b).1
  constructor
  · change s.takeoff a b (!a) (c.tap (count n+1)+↑(tick sync n b))≠c.row (epoch n b) _
    have r : c.row (epoch n b) (c.tap (count n+1))=a := (values sync n a b).1
    rw [m,r,Socket.takeoff,put,if_pos rfl];cases a <;> decide
  intro i l
  change c.tap (count n+1)<i at l
  change s.takeoff a b (!a) (i+↑(tick sync n b))=run (s.seed a b) s.time (i+↑(tick sync n b))
  rw [Socket.takeoff,put,if_neg (by omega),s.installed]

def following := Coupler.Rank.moveClock (sender sync n a b) (delay sync n a b)
def switched (i : Int) := (layout sync n b).project a b a (!b) (i+↑(tick sync n b))

theorem movedRead :
    let c := following sync n a b
    parse c 18 (c.row (epoch n b)) (count n) (payload n a b)=true ∧
    ∀ i, c.row (epoch n b) i=run (seed sync n a b) (tick sync n b+delay sync n a b)
      (i+↑(tick sync n b)) := by
  let c := following sync n a b
  have e : c.E+epoch n b=age (count n) (payload n a b) := Fuse.rawAge n a b
  have l : (payload n a b).length≤Queue.Binary.capacity c 18 (count n) := by
    rw [Fuse.lengthPayload,Queue.Binary.capacity]
    unfold Fuse.count;omega
  refine ⟨(Queue.Binary.parsed c e l ..).mpr ⟨rfl,rfl⟩,?_⟩
  intro i
  change run (run (seed sync n a b) (delay sync n a b)) (tick sync n b) _=_
  rw [←run_add,Nat.add_comm];rfl

theorem atGate :
    let c := following sync n a b
    Rightmost (switched sync n a b) (c.row (epoch n b)) (c.tap (count n+2)) := by
  let s := layout sync n b
  let c := following sync n a b
  have r : c.tap (count n+2)+↑(tick sync n b)=s.lower a+↑(delay sync n a b) := by
    have w : (sender sync n a b).tap (count n+2)+↑(tick sync n b)=s.lower a :=
      (ranks sync n a b).2
    rw [show c=following sync n a b from rfl,following,Coupler.Rank.moveTap]
    omega
  have h (i : Int) : c.row (epoch n b) i=s.nearing a b a (i+↑(tick sync n b)) := by
    change run (run (s.seed a b) (delay sync n a b)) (tick sync n b) (i+↑(tick sync n b))=_
    have e : s.takeoff a b a=run (s.seed a b) s.time := by
      rw [Socket.departureAt,ordinary];exact (s.installed a b).symm
    rw [←run_add,Nat.add_comm,run_add,Socket.nearing,e];rfl
  have v : s.nearing a b a (s.lower a+↑(delay sync n a b))=(!b) :=
    (across sync n a b a _ (Nat.le_refl _)).2
  dsimp only
  constructor
  · change s.project a b a (!b) (c.tap (count n+2)+↑(tick sync n b))≠c.row (epoch n b) _
    rw [h,r,v,Socket.project,put,if_pos (show s.lower a+↑(delay sync n a b)=
        s.lower a+↑(flight (s.g a)) from rfl)]
    cases b <;> decide
  intro i l
  change c.tap (count n+2)<i at l
  change s.project a b a (!b) (i+↑(tick sync n b))=c.row (epoch n b) i
  change c.tap (count n+2)+↑(tick sync n b)=s.lower a+↑(flight (s.g a)) at r
  rw [h,Socket.project,put,if_neg (by omega)]

theorem erasedSecond (j : Nat) (w : Word) (u v : Bool)
    (f : parse (following sync n a b) 18 (switched sync n a b) j (u::v::w)=true) :
    count n=j ∧ u=a ∧ v=(!b) := by
  let c := following sync n a b
  obtain ⟨z,h⟩ := Fuse.generatedPair n a b
  have e : c.E+epoch n b=age (count n) (payload n a b) := Fuse.rawAge n a b
  rw [h] at e
  have m := atGate sync n a b
  have l : c.tap (count n+2)<c.tap (count n+1) := c.decrease _
  have g := Coupler.Rank.address e m f (Int.le_of_lt l)
  subst j
  have q : c.tap (count n+2)≤c.d := by unfold Clock.tap;omega
  have r := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    count n+2≤Queue.Binary.bits c 18 (count n) (u::v::w))
  have t := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    count n+3≤Queue.Binary.bits c 18 (count n) (u::v::w))
  rw [Coupler.Rank.head] at r
  rw [Coupler.Rank.pair] at t
  have y := r.mpr (Int.le_refl _)
  refine ⟨rfl,y.symm,Bool.eq_not_of_ne (fun z => ?_)⟩
  exact Int.not_le.mpr (c.decrease (count n+2)) (t.mp ⟨y,z.symm⟩)

end Rule30.Copper.Dart
