import Rule30.CompassGrowthCounterRaceSumDirection

/-!
A bounded initial replacement reaches one of the actual borrow
instructions. The zero exit goes to halt. Its first stationary
report follows three ticks later. This diagnostic starts from
a different initial row and never edits a running orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Interlock (time Clear sync)
open Stop (detector)
variable {p s m y k i : Nat} {r : Option (Fin 13)} {z : Row}

theorem openFor (a : Pass p s m y r z) (h : s+14≤visit p k) (e : k<m+y) :
    Clear (run z (time p k)) := by
  have u := a.stage.roomFor a.stage.bound
  have b := a.stage.ready
  have g := b.mount (by omega)
  intro t l j c d
  let v := time p k+t-s
  have q : s+v=time p k+t := by unfold v time;omega
  have f : s+v≤visit p (m+y) := by unfold time visit at *;omega
  have x := b.ideal.low f j (by omega)
  rw [←run_add,←q,run_add,g.above (by unfold gap finish;omega),x,
    behind _ _ (by unfold ray;unfold time visit at *;omega),←run_add,periodic,periodic]
  apply Queue.Flare.same
  unfold time visit base at q
  omega


theorem borrowAlarm (a : Live p s m y r z) (h : 0<y/13) (q : hit (phase y)=false)
    (b : i<width y) (c : borrow y=true) :
    let t := correction p m y i
    let v := Interlock.patch z (t-14)
    (∀ j : Int,j< (-5:Int)-↑t ∨ (5:Int)-↑t<j → v j=z j) ∧
    fromTune p y i (run z t)=tune p y (i+1) ∧
    fromTune p y i (run v t)=done p 0 (effect (phase y) (y/13) i) ∧
    (∀ u≤t+3,¬detector.fires (run z u)) ∧ Queue.Flare.first v (t+3) := by
  let n := lastX m y+1+i
  let t := visit p n
  let v := Interlock.patch z (time p n)
  have f := sync p n
  have w := width_le y
  have l : finish p (m+y)+14≤t := by dsimp [finish,t,n,visit,lastX,refill];omega
  have u : n<origin m y := by dsimp [n,origin,delay];split <;> omega
  have d := openFor (a.next h q).toPass l (show n<origin m y+rebuild y by omega)
  have g := (Interlock.put z (time p n)).first d
  have no (k : Nat) (e : k≤t+3) : ¬detector.fires (run z k) := by
    by_cases r' : k<s
    · exact a.dark k r'
    exact a.toPass.dark q (by omega) (by dsimp [t,visit] at e;unfold visit;omega)
  have pos := correctRead a.toPass q b
  change zero (run z t)=false at pos
  have neg : zero (run v t)=true := by
    have j := (Interlock.difference z (time p n)).after (t+1)
    rw [show (-9:Int)-↑(time p n)+↑(t+1:Nat)=6 by dsimp [t];omega,run,run] at j
    exact (by decide : ∀ x y : Bool,x≠y → (!y)=false → (!x)=true) _ _ j.1 pos
  change (∀ j : Int,j< (-5:Int)-↑t ∨ (5:Int)-↑t<j → v j=z j) ∧
    fromTune p y i (run z t)=_ ∧ fromTune p y i (run v t)=_ ∧ _ ∧ Queue.Flare.first v (t+3)
  refine ⟨fun j e => Interlock.outside _ _ _ (by dsimp [t] at e;omega),?_,?_,no,?_⟩
  · simp [fromTune,pos]
  · simp [fromTune,neg,c]
  rw [show t+3=time p n+17 by dsimp [t];omega]
  apply Queue.Flare.first.shift g
  intro j e x
  rw [Queue.Flare.lit,Interlock.pre _ _ _ _ (by omega),Interlock.pre _ _ _ _ (by omega),
    Interlock.pre _ _ _ _ (by omega),Interlock.pre _ _ _ _ (by omega)] at x
  exact no j (by dsimp [t];omega) ((Stop.fires _).mpr x)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
