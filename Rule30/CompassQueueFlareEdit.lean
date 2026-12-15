import Rule30.CompassQueueFlareSignal

/-! A diagnostic run changing only the freshly written symbol.
The first alarm is delayed. The altered orbit eventually reports. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
open Fast (Top)
open Rounds (walk waits due)

def flip (x : Row) (a : Int) : Row := fun i => if i=a then !(x i) else x i
def edited (n : Nat) := flip (run (board n [true]) 196) (site n+214)
def intact (t y : Nat) := Rounds.edge t || (y.testBit 0==bit (47+39*↑t))
def test (z : Nat) :=
  let y := walk z 9 ^^^ 2^214
  let u := Watched.tick (Rounds.edge 9) y
  let v := Watched.tick (Rounds.edge 10) u
  intact 9 y && intact 10 u && (v%16==8) && waits due 282 v

private theorem flipped {x : Row} {a : Int} {y : Nat} (h : Top x a y) (k : Nat) :
    Top (flip x (a+↑k)) a (y ^^^ 2^k) := by
  intro i
  rw [flip,h i,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

private theorem keep {x : Row} {a : Int} {y t : Nat}
    (g : Base x a (47+39*↑t)) (h : Top x a y) (b : intact t y=true) :
    Base (Rule30.step x) a (47+39*↑(t+1:Nat)) := by
  have z : bit (47+39*↑t-1)=true ∨ x a=bit (47+39*↑t) := by
    rw [intact,Rounds.edge,Bool.or_eq_true,beq_iff_eq] at b
    rw [show (47:Int)+39*↑t-1=46+39*↑t by omega,show x a=y.testBit 0 by simpa using h 0]
    exact b
  have r := g.next (d:=false) (.inr z)
  rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
    show (47:Int)+39*↑t+39=47+39*↑(t+1:Nat) by omega] at r
  exact r

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
private theorem checked : waits test 17 (fuel [true])=true := by decide +kernel

theorem delayed (n : Nat) : first (edited n) (3133+26*n) := by
  obtain ⟨z,e,b,h,_⟩ := Rounds.through (ready n [true]) (Rounds.initial n _) checked
  let y := walk z 9 ^^^ 2^214
  let u := Watched.tick (Rounds.edge 9) y
  let v := Watched.tick (Rounds.edge 10) u
  change (intact 9 y && intact 10 u && (v%16==8) && waits due 282 v)=true at e
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  have r : Top (edited n) (site n) y := by
    rw [edited,show 196=11*17+9 by decide,run_add]
    exact flipped (Rounds.path b h (by decide : 9≤11)) 214
  have g : Base (edited n) (site n) (47+39*↑(9:Nat)) := by
    intro i hi
    rw [edited,flip,if_neg (by omega),show 196=11*17+9 by decide,run_add]
    exact (b.prefix 9 (by decide)).1 i hi
  have a := keep g r e.1.1.1
  have w : Top (run (edited n) 1) (site n) u := Rounds.step g r
  have f := keep a w e.1.1.2
  have d : Top (run (edited n) 2) (site n) v := Rounds.step a w
  have armed : Armed (run (edited n) 2) (site n) :=
    ⟨f.phase (by decide),(Rounds.packed d 4).trans e.1.2⟩
  rw [show 3133+26*n=2+(11*282+11+flightTime n) by unfold flightTime;omega]
  apply first.shift (Rounds.alarm armed d e.2)
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact g.quiet (by unfold site;omega) (by unfold site;omega)
  exact a.quiet (by unfold site;omega) (by unfold site;omega)

theorem difference (n : Nat) :
    first (run (board n [true]) 196) (1406+26*n) ∧
    first (edited n) (3133+26*n) := by
  have a := sent n
  refine ⟨⟨?_,?_⟩,delayed n⟩
  · rw [←run_add,show 196+(1406+26*n)=1602+26*n by omega]
    exact a.1
  intro t ht
  rw [←run_add]
  exact a.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
