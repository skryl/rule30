import Rule30.CompassGrowthCounterRaceStrideSim

/-!
One physical edit, the two succeeding instruction visits and
the delayed-column comparison at the exact STOP date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Beacon (Marker press)
open Stop (detector)

def meet (q : Nat) := mark .east false (1144*(q:Int))
def lift (q : Nat) (z : Row) := frame z (2+1144*q)
def arrived (q : Nat) (z : Row) : View := ⟨meet q,lift q z⟩

variable {x y t : Nat} {z : Row}

theorem site (q : Nat) (z : Row) (j : Int) :
    lift q z ((meet q).u+3*j)=z j := by
  unfold lift
  rw [reads _ _ _ 0 _ (by dsimp [mark,meet,pending];omega),Int.zero_add]

theorem normal (a : Marker z 0) (q : Nat) :
    (watch (arrived q z) 11).reader=mark (.west false) true (1144*(q:Int)-22) := by
  have e : issue .east false (1144*(q:Int)) (lift q z)=⟨.west false,true,.left,11⟩ := by
    change route .east false _ (lift q z ((meet q).u+3*8))=_
    rw [site,(March.endpoints a).1]
    rfl
  unfold lift at e
  rw [arrived,meet,lift,(progress e).1]
  rfl

theorem changed (a : Marker z 0) (q : Nat) :
    (watch (arrived q (press z 0)) 1).reader=mark .half false (1144*(q:Int)+4) ∧
    (watch (arrived q (press z 0)) 2).reader=mark .stop false (1144*(q:Int)+5) := by
  have e : issue .east false (1144*(q:Int)) (lift q (press z 0))=⟨.half,false,.right,1⟩ := by
    change route .east false _ (lift q (press z 0) ((meet q).u+3*8))=_
    rw [site,(March.altered a).2.1]
    rfl
  have g : issue .half false (1144*(q:Int)+4) (frame (step (press z 0)) (2+1144*q+1))=
      ⟨.stop,false,.still,1⟩ := by
    simp only [issue,offset,route,show shift false=0 by rfl]
    rw [reads _ _ _ 1 _ (by omega),show (1:Int)+(8-↑(0:Nat))=9 by decide,
      (March.altered a).2.2.1]
    rfl
  unfold lift at e
  have p := (progress e).1
  change watch (arrived q (press z 0)) 1=
    ⟨mark .half false (1144*(q:Int)+4),frame (step (press z 0)) (2+1144*q+1)⟩ at p
  constructor
  · rw [p]
  rw [show 2=1+1 from rfl,plus,p,(progress g).1]
  dsimp [travel,speed]
  rw [show 1144*(q:Int)+4+1=1144*(q:Int)+5 by omega]

structure Fork (x q t : Nat) (z : Row) : Prop where
  base : simulation.Rel ⟨.east,2*q,0⟩ (run z t)
  actual : watch (boot z) t=arrived q (run z t)
  west : (watch (boot z) (t+11)).reader=mark (.west false) true (1144*(q:Int)-22)
  dark : ¬detector.eventually z
  steady : Silence (run z) (listen x)
  zero : run z t 8=false
  one : press (run z t) 0 8=true
  only : ∀ i : Int,i≠8 → press (run z t) 0 i=run z t i
  extra : March.simulation.Rel (March.injection q) (press (run z t) 0)
  debit : March.single (March.injection q)=March.remainder q
  written : step (press (run z t) 0) 9=true
  half : (watch (arrived q (press (run z t) 0)) 1).reader=mark .half false (1144*(q:Int)+4)
  last : March.single (March.remainder q)=March.halt (2*q)
  stop : (watch (arrived q (press (run z t) 0)) 2).reader=mark .stop false (1144*(q:Int)+5)
  broken : Break (edit z t) (listen x) t
  event : detector.fires (edit z t (t+16))
  before : ∀u<t+16,¬detector.fires (edit z t u)

theorem redirect (h : x<y) (j : Nat) :
    let q := March.size (y-x) j
    Fork x q (March.testX x+2+1144*q) (Race.code.row (March.input x y)) := by
  dsimp only
  rw [March.encoded]
  let q := March.size (y-x) j
  let z := March.physical x y
  let t := March.testX x+2+1144*q
  obtain ⟨v,a⟩ := returned h j
  change Marker (run z t) 0 at a
  have e : watch (boot z) t=arrived q (run z t) := v.current
  obtain ⟨u,w,b,l,f⟩ := March.altered a
  have r := (clock h j).2
  rw [March.encoded] at r
  refine ⟨.inl ⟨x,y,t,⟨v.trail,v.safe⟩,rfl⟩,e,?_,March.never h,quiet h,u,w,fun _ g => if_neg g,
    .inl ⟨_,.inject a⟩,rfl,b,(changed a q).1,rfl,(changed a q).2,r,?_,?_⟩
  · change (watch (boot z) (t+11)).reader=_
    rw [plus,e,normal a]
  · change detector.fires (edit z t (t+16))
    rw [edit,if_neg (by omega),Nat.add_sub_cancel_left]
    exact l
  intro n p
  change ¬detector.fires (edit z t n)
  change n<t+16 at p
  rw [edit]
  split
  · exact fun g => March.never h ⟨n,g⟩
  exact f _ (by omega)

theorem arbitrarily_late (h : x<y) (b : Nat) :
    ∃q t,b<q ∧ b<t ∧ Fork x q t (Race.code.row (March.input x y)) :=
  ⟨_,_,(late h b).1,(late h b).2,redirect h b⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
