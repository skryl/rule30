import Rule30.DoubleTapeTritGuard

/-! A joint zero flag can execute an instruction on the stationary
PC. The arithmetic and all later trit maps run on a single orbit.
The same load also accepts a wait on a geometric Compass record. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
open Ruler Receiver.Socket Two.Feedback.Five Routing.Op
set_option Elab.async false

variable {x y : Row} {k a m n d c t : Nat} {p q : Bool} {s : PC}
variable {P : Three.Program} {h : Option Nat}

theorem Ready.ofPoint {o : Int} (l : LeftEq (Station.Coupled.point x o t) (arm d p s y))
    (b : frame x t o=q) (g : frame x t (o+1)=true) (wide : d=83 ∨ 608≤d) :
    Ready (Station.Coupled.station x o t d) t d p s q y := by
  refine ⟨Station.Coupled.point x o t,l,?_,?_,Station.Coupled.station.arrive _ _ _ _,wide⟩
  · rw [Station.Coupled.point,shift,Int.zero_add,b]
  rw [Station.Coupled.point,shift,Int.add_comm,g]

namespace Counter
open Station.Coupled (station point core live guard)

def row (k a m n d : Nat) (p : Bool) (s : PC) (y : Row) :=
  station (core k a m n (arm d p s y)) (Transfer.floorRay k) (Joint.time k m) d

def test (a m n : Nat) := decide (m=n) && decide (a=0)
def date (k m d : Nat) := Joint.time k m+delay d
def edit (k a m n d : Nat) (p : Bool) (s : PC) (y : Row) :=
  Recurrent.toggle (run (row k a m n d p s y) (Joint.test k m)) (Station.Coupled.site k d)

theorem ready (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Ready (row k a m n d p s y) (Joint.time k m) d p s (test a m n) y :=
  Ready.ofPoint (Station.Coupled.supplied le) (Joint.result (live _ _ _ _ _) small le)
    (guard (live _ _ _ _ _) le) wide

theorem physical (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    let x := row k a m n d p s y
    let z := run x (Joint.time k m+8*d)
    z (-1)=p ∧ z (-8)=decide (s≠1) ∧ z (-7)=decide (s≠2) ∧ z 0=test a m n ∧
      Three.read (run x (date k m d))=Trit.apply (z (-1)) (pc z) (z 0) :=
  (ready small le wide).physical

theorem arithmetic (small : a<4^(k+1)) {i : Nat} (le : i≤n) (m d : Nat) (p : Bool)
    (s : PC) (y : Row) :
    let t := Joint.start k i
    let o := Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)
    let z := shift (run (row k a m n d p s y) t) (↑t-o)
    Direction.Cascade.mirrored (Transfer.closing z k) (k+1)+(decide (i=n)).toNat=
      a+4^(k+1)*(Transfer.overflow z k).toNat ∧
    Transfer.overflow z k=test a i n := by
  dsimp only
  rw [row,Station.Coupled.station.position,
    show ∀ (x : Row) (j o : Int), shift (shift x (j-o)) (o-j)=x from
      fun x j o => by funext u;rw [shift,shift,show u+(o-j)+(j-o)=u by omega]]
  exact Joint.subtract (live _ _ _ _ _) small le

theorem clock (small : a<4^(k+1)) (le : m≤n)
    (wide : Station.Port.depth (Joint.time k m)≤d) (z : PC) (w : Nat) :
    (Three.bell z).fires (run (row k a m n d p s (script P h)) w) ↔
    ∃ i, valid h i ∧ w=date k m d+3232*i ∧ Three.eval P (apply p s (test a m n)) i=z :=
  (ready small le (Or.inr (by unfold Station.Port.depth at wide;omega : 608≤d))).clock
    (by unfold Station.Port.depth at wide;omega) z w

theorem wire (small : a<4^(k+1)) (le : m≤n) (d : Nat) (p : Bool) (s : PC) (y : Row) :
    run (row k a m n d p s y) (Joint.test k m) (Station.Coupled.site k d)=decide (m=n) := by
  have e := (Joint.add (live k a m n (arm d p s y)) small le).2.1
  rw [←add] at e
  rw [row,Station.Coupled.station.position,shift,
    show Station.Coupled.site k d+(Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)-↑(Joint.test k m))=200 by
      unfold Station.Coupled.site Transfer.floorRay Joint.time Joint.relay Joint.test;omega]
  exact e

theorem edit.position (k a m n d : Nat) (p : Bool) (s : PC) (y : Row) :
    edit k a m n d p s y=
      station (Joint.edit (core k a m n (arm d p s y)) k m) (Transfer.floorRay k)
        (Joint.time k m-Joint.test k m) d := by
  rw [edit,row,Station.Coupled.station.position]
  have eq : Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)-↑(Joint.test k m)=
      Transfer.floorRay k+↑(Joint.time k m-Joint.test k m:Nat)-↑(8*d:Nat) := by
    unfold Joint.time Joint.relay Joint.test
    omega
  funext i
  rw [Recurrent.toggle,shift,station,shift,Joint.edit,FromRay.change,Recurrent.toggle,eq]
  have same : i=Station.Coupled.site k d ↔
      i+(Transfer.floorRay k+↑(Joint.time k m-Joint.test k m:Nat)-↑(8*d:Nat))=200 := by
    unfold Station.Coupled.site Transfer.floorRay Joint.time Joint.relay Joint.test
    omega
  simp only [same]

theorem edit.ready (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Ready (edit k a m n d p s y) (Joint.time k m-Joint.test k m) d p s
      (decide (m<n) && decide (a=0)) y := by
  rw [edit.position]
  have f := live k a m (Joint.other m n) (arm d p s y)
  have g := Joint.larger m n
  apply Ready.ofPoint _ _ _ wide
  · intro i hi
    rw [point,shift,Station.Coupled.switched le _ (by omega)]
    exact Station.Coupled.supplied g i hi
  · rw [Station.Coupled.switched le _ (by omega),Joint.result f small g,Joint.flag,Joint.reverse,
      show (!decide (m=n))=decide (m<n) by
        rw [Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq];omega]
  rw [Station.Coupled.switched le _ (by omega),guard f g]

theorem edit.clock (small : a<4^(k+1)) (le : m≤n)
    (wide : Station.Port.depth (Joint.time k m)≤d) (z : PC) (w : Nat) :
    (Three.bell z).fires (run (edit k a m n d p s (script P h)) w) ↔
    ∃ i, valid h i ∧ Joint.test k m+w=date k m d+3232*i ∧
      Three.eval P (apply p s (decide (m<n) && decide (a=0))) i=z := by
  have r := edit.ready (p:=p) (s:=s) (y:=script P h) small le
    (Or.inr (by unfold Station.Port.depth at wide;omega : 608≤d))
  have e : Joint.test k m≤Joint.time k m := by
    unfold Joint.test Joint.time Joint.relay;omega
  rw [r.clock (by unfold Station.Port.depth at wide;omega)]
  exact exists_congr (fun _ => and_congr Iff.rfl (and_congr (by unfold date;omega) Iff.rfl))

end Counter

namespace Marker
def row (x : Row) (n d : Nat) (p : Bool) (s : PC) (y : Row) :=
  Station.Coupled.station (Station.Tap.source x n (arm d p s y)) (-1) (Station.Tap.time n) d

theorem ready (f : Record c x) (ge : 9*n≤c) (wide : d=83 ∨ 608≤d) :
    Ready (row x n d p s y) (Station.Tap.time n) d p s (decide (9*n=c)) y := by
  obtain ⟨l,b,g⟩ := Station.Tap.source.send (y:=arm d p s y) f ge
  exact Ready.ofPoint l b g wide

theorem clock (f : Record c x) (ge : 9*n≤c)
    (wide : Station.Port.depth (Station.Tap.time n)≤d) (z : PC) (w : Nat) :
    (Three.bell z).fires (run (row x n d p s (script P h)) w) ↔
    ∃ i, valid h i ∧ w=Station.Tap.time n+delay d+3232*i ∧
      Three.eval P (apply p s (decide (9*n=c))) i=z :=
  (ready f ge (Or.inr (by unfold Station.Port.depth at wide;omega : 608≤d))).clock
    (by unfold Station.Port.depth at wide;omega) z w

end Marker
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
