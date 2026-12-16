import Rule30.CopperAtlasSimulation

/-! Separate interventions at the head and at collision. Each invalidates the old source prefix at its respective rank. -/
namespace Rule30.Copper.Atlas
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
variable (p : Program) (w : Word)
variable (a b : Bool)

theorem arm :
    let c := sender p w a b
    c.E+strobe p w a b (send p w)=age (send p w) (choice p w a b) ∧
    (choice p w a b).length≤Queue.Binary.capacity c (rawSize p w) (send p w) := by
  have h := (Queue.Binary.reaches (c:=sender p w a b) (p:=program p)
    (w:=input p w a b) (k:=send p w) rfl (fun i l => ready p w a b i (by omega))).2
  rw [show state (program p) (input p w a b) (send p w)=cfg p 10 (choice p w a b)
    from decision p w a b] at h
  exact h

theorem erasedHead (j : Nat) (w₁ : Word) :
    let s := layout p w a b
    let y := s.takeoff a b (!a)
    let z := fun i : Int => y (i+↑(tick p w a b))
    ¬parse (sender p w a b) (rawSize p w) z j (a::w₁)=true := by
  let c := sender p w a b
  let s := layout p w a b
  have e : c.E+strobe p w a b (send p w)=age (send p w) (choice p w a b) := (arm p w a b).1
  unfold choice at e
  dsimp only
  apply Queue.Binary.noHead e
  have m : c.tap (send p w+1)+↑(tick p w a b)=s.upper a := (ranks p w a b).1
  constructor
  · change s.takeoff a b (!a) (c.tap (send p w+1)+↑(tick p w a b))≠c.row (strobe p w a b (send p w)) _
    have r : c.row (strobe p w a b (send p w)) (c.tap (send p w+1))=a := (joint p w a b).2.1
    rw [m,r,Dart.Socket.takeoff,Dart.put,if_pos rfl];cases a <;> decide
  intro i l
  change c.tap (send p w+1)<i at l
  change s.takeoff a b (!a) (i+↑(tick p w a b))=run (s.seed a b) s.time (i+↑(tick p w a b))
  rw [Dart.Socket.takeoff,Dart.put,if_neg (by omega),s.installed]

def following := Coupler.Rank.moveClock (sender p w a b) (delay p w a b)
def switched (i : Int) := (layout p w a b).project a b a (!b) (i+↑(tick p w a b))

theorem movedRead :
    let c := following p w a b
    parse c (rawSize p w) (c.row (strobe p w a b (send p w))) (send p w) (choice p w a b)=true ∧
    ∀ i, c.row (strobe p w a b (send p w)) i=run (seed p w a b) (tick p w a b+delay p w a b)
      (i+↑(tick p w a b)) := by
  let c := following p w a b
  have e : c.E+strobe p w a b (send p w)=age (send p w) (choice p w a b) := (arm p w a b).1
  have l : (choice p w a b).length≤Queue.Binary.capacity c (rawSize p w) (send p w) := (arm p w a b).2
  refine ⟨(Queue.Binary.parsed c e l ..).mpr ⟨rfl,rfl⟩,?_⟩
  intro i
  change run (run (seed p w a b) (delay p w a b)) (tick p w a b) _=_
  rw [←run_add,Nat.add_comm];rfl

theorem atGate :
    let c := following p w a b
    Rightmost (switched p w a b) (c.row (strobe p w a b (send p w))) (c.tap (send p w+2)) := by
  let s := layout p w a b
  let c := following p w a b
  have r : c.tap (send p w+2)+↑(tick p w a b)=s.lower a+↑(delay p w a b) := by
    have z : (sender p w a b).tap (send p w+2)+↑(tick p w a b)=s.lower a :=
      (ranks p w a b).2
    rw [show c=following p w a b from rfl,following,Coupler.Rank.moveTap]
    omega
  have h (i : Int) : c.row (strobe p w a b (send p w)) i=s.nearing a b a (i+↑(tick p w a b)) := by
    change run (run (s.seed a b) (delay p w a b)) (tick p w a b) (i+↑(tick p w a b))=_
    have e : s.takeoff a b a=run (s.seed a b) s.time := by
      rw [Dart.Socket.departureAt,Dart.ordinary];exact (s.installed a b).symm
    rw [←run_add,Nat.add_comm,run_add,Dart.Socket.nearing,e];rfl
  have v : s.nearing a b a (s.lower a+↑(delay p w a b))=(!b) :=
    (across p w a b a _ (Nat.le_refl _)).2
  dsimp only
  constructor
  · change s.project a b a (!b) (c.tap (send p w+2)+↑(tick p w a b))≠c.row (strobe p w a b (send p w)) _
    rw [h,r,v,Dart.Socket.project,Dart.put,if_pos (show s.lower a+↑(delay p w a b)=
        s.lower a+↑(Dart.flight (s.g a)) from rfl)]
    cases b <;> decide
  intro i l
  change c.tap (send p w+2)<i at l
  change s.project a b a (!b) (i+↑(tick p w a b))=c.row (strobe p w a b (send p w)) i
  change c.tap (send p w+2)+↑(tick p w a b)=s.lower a+↑(Dart.flight (s.g a)) at r
  rw [h,Dart.Socket.project,Dart.put,if_neg (by omega)]

theorem erasedSecond (j : Nat) (w₁ : Word) (u v : Bool)
    (f : parse (following p w a b) (rawSize p w) (switched p w a b) j (u::v::w₁)=true) :
    send p w=j ∧ u=a ∧ v=(!b) := by
  let c := following p w a b
  have e : c.E+strobe p w a b (send p w)=age (send p w) (choice p w a b) := (arm p w a b).1
  unfold choice at e
  have m := atGate p w a b
  have l : c.tap (send p w+2)<c.tap (send p w+1) := c.decrease _
  have g := Coupler.Rank.address e m f (Int.le_of_lt l)
  subst j
  have q : c.tap (send p w+2)≤c.d := by unfold Clock.tap;omega
  have r := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    send p w+2≤Queue.Binary.bits c (rawSize p w) (send p w) (u::v::w₁))
  have t := Coupler.Rank.shared e m f q (by unfold Queue.Binary.bits;omega :
    send p w+3≤Queue.Binary.bits c (rawSize p w) (send p w) (u::v::w₁))
  rw [Coupler.Rank.head] at r
  rw [Coupler.Rank.pair] at t
  have y := r.mpr (Int.le_refl _)
  refine ⟨rfl,y.symm,Bool.eq_not_of_ne (fun z => ?_)⟩
  exact Int.not_le.mpr (c.decrease (send p w+2)) (t.mp ⟨y,z.symm⟩)

end Rule30.Copper.Atlas
