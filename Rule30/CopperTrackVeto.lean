import Rule30.CopperTrackSignal

/-! Causal checks for each operand. Editing the departing head or the second pin at collision changes the two-symbol parse. Any reassigned pair determines the gate outcome. -/
namespace Rule30.Copper.Track.Fixture
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)
variable (z₀ : Fixture)
theorem arm :
    let c := sender z₀
    c.E+strobe z₀ (z₀.send)=age (z₀.send) (z₀.choice) ∧
    (z₀.choice).length≤Queue.Binary.capacity c (rawSize z₀) (z₀.send) := by
  have h := (Queue.Binary.reaches (c:=sender z₀) (p:=z₀.prog)
    (w:=z₀.input) (k:=z₀.send) rfl (fun i l => z₀.ready i (by omega))).2
  rw [actual] at h
  exact h

theorem erasedHead (j : Nat) (w₁ : Word) :
    let s := layout z₀
    let y := s.takeoff z₀.a z₀.b (!z₀.a)
    let z := fun i : Int => y (i+↑(tick z₀))
    ¬parse (sender z₀) (rawSize z₀) z j (z₀.a::w₁)=true := by
  let c := sender z₀
  let s := layout z₀
  have e : c.E+strobe z₀ (z₀.send)=age (z₀.send) (z₀.choice) := (arm z₀).1
  unfold choice at e
  dsimp only
  apply Queue.Binary.noHead e
  have m : c.tap (z₀.send+1)+↑(tick z₀)=s.upper z₀.a := (ranks z₀).1
  constructor
  · change s.takeoff z₀.a z₀.b (!z₀.a) (c.tap (z₀.send+1)+↑(tick z₀))≠c.row (strobe z₀ (z₀.send)) _
    have r : c.row (strobe z₀ (z₀.send)) (c.tap (z₀.send+1))=z₀.a := (joint z₀).2.1
    rw [m,r,Dart.Socket.takeoff,Dart.put,if_pos rfl];exact (show ∀ b : Bool,(!b)≠b by decide) _
  intro i l
  change c.tap (z₀.send+1)<i at l
  change s.takeoff z₀.a z₀.b (!z₀.a) (i+↑(tick z₀))=run (s.seed z₀.a z₀.b) s.time (i+↑(tick z₀))
  rw [Dart.Socket.takeoff,Dart.put,if_neg (by omega),s.installed]

def following := Coupler.Rank.moveClock (sender z₀) (delay z₀)
def switched (i : Int) := (layout z₀).project z₀.a z₀.b z₀.a (!z₀.b) (i+↑(tick z₀))

theorem movedRead :
    let c := following z₀
    parse c (rawSize z₀) (c.row (strobe z₀ (z₀.send))) (z₀.send) (z₀.choice)=true ∧
    ∀ i, c.row (strobe z₀ (z₀.send)) i=run (seed z₀) (tick z₀+delay z₀)
      (i+↑(tick z₀)) := by
  let c := following z₀
  have e : c.E+strobe z₀ (z₀.send)=age (z₀.send) (z₀.choice) := (arm z₀).1
  have l : (z₀.choice).length≤Queue.Binary.capacity c (rawSize z₀) (z₀.send) := (arm z₀).2
  refine ⟨(Queue.Binary.parsed c e l ..).mpr ⟨rfl,rfl⟩,?_⟩
  intro i
  change run (run (seed z₀) (delay z₀)) (tick z₀) _=_
  rw [←run_add,Nat.add_comm];rfl

theorem atGate :
    let c := following z₀
    Rightmost (switched z₀) (c.row (strobe z₀ (z₀.send))) (c.tap (z₀.send+2)) := by
  let s := layout z₀
  let c := following z₀
  have r : c.tap (z₀.send+2)+↑(tick z₀)=s.lower z₀.a+↑(delay z₀) := by
    have z : (sender z₀).tap (z₀.send+2)+↑(tick z₀)=s.lower z₀.a :=
      (ranks z₀).2
    rw [show c=following z₀ from rfl,following,Coupler.Rank.moveTap]
    omega
  have h (i : Int) : c.row (strobe z₀ (z₀.send)) i=s.nearing z₀.a z₀.b z₀.a (i+↑(tick z₀)) := by
    change run (run (s.seed z₀.a z₀.b) (delay z₀)) (tick z₀) (i+↑(tick z₀))=_
    have e : s.takeoff z₀.a z₀.b z₀.a=run (s.seed z₀.a z₀.b) s.time := by
      rw [Dart.Socket.departureAt,Dart.ordinary];exact (s.installed z₀.a z₀.b).symm
    rw [←run_add,Nat.add_comm,run_add,Dart.Socket.nearing,e];rfl
  have v : s.nearing z₀.a z₀.b z₀.a (s.lower z₀.a+↑(delay z₀))=(!z₀.b) :=
    (across z₀ z₀.a _ (Nat.le_refl _)).2
  dsimp only
  constructor
  · change s.project z₀.a z₀.b z₀.a (!z₀.b) (c.tap (z₀.send+2)+↑(tick z₀))≠c.row (strobe z₀ (z₀.send)) _
    rw [h,r,v,Dart.Socket.project,Dart.put,if_pos (show s.lower z₀.a+↑(delay z₀)=
        s.lower z₀.a+↑(Dart.flight (s.g z₀.a)) from rfl)]
    exact (show ∀ b : Bool,(!(!b))≠(!b) by decide) _
  intro i l
  change c.tap (z₀.send+2)<i at l
  change s.project z₀.a z₀.b z₀.a (!z₀.b) (i+↑(tick z₀))=c.row (strobe z₀ (z₀.send)) i
  change c.tap (z₀.send+2)+↑(tick z₀)=s.lower z₀.a+↑(Dart.flight (s.g z₀.a)) at r
  rw [h,Dart.Socket.project,Dart.put,if_neg (by omega)]

theorem erasedSecond (j : Nat) (w₁ : Word) (u v : Bool)
    (f : parse (following z₀) (rawSize z₀) (switched z₀) j (u::v::w₁)=true) :
    z₀.send=j ∧ u=z₀.a ∧ v=(!z₀.b) := by
  let c := following z₀
  have e : c.E+strobe z₀ (z₀.send)=age (z₀.send) (z₀.choice) := (arm z₀).1
  unfold choice at e
  have m := atGate z₀
  have l : c.tap (z₀.send+2)<c.tap (z₀.send+1) := c.decrease _
  have g := Coupler.Rank.address e m f (Int.le_of_lt l)
  subst j
  have q : c.tap (z₀.send+2)≤c.d := by unfold Clock.tap;omega
  have r := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    z₀.send+2≤Queue.Binary.bits c (rawSize z₀) (z₀.send) (u::v::w₁))
  have t := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    z₀.send+3≤Queue.Binary.bits c (rawSize z₀) (z₀.send) (u::v::w₁))
  rw [Coupler.Rank.head] at r
  rw [Coupler.Rank.pair] at t
  have y := r.mpr (Int.le_refl _)
  refine ⟨rfl,y.symm,Bool.eq_not_of_ne (fun z => ?_)⟩
  exact Int.not_le.mpr (c.decrease (z₀.send+2)) (t.mp ⟨y,z.symm⟩)


theorem diagnostic (u v : Bool) :
    let s := layout z₀
    let y := s.trial z₀.a z₀.b u v
    ((∃t,hit (y t) 0) ↔ active u v) ∧
    (active u v → hit (y (date z₀)) 0 ∧ ∀t<date z₀, ¬hit (y t) 0) :=
  ⟨(layout z₀).diagnostic z₀.a z₀.b u v,(layout z₀).onset z₀.a z₀.b u v⟩

end Rule30.Copper.Track.Fixture
