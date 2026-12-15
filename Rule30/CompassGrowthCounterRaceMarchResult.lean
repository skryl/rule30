import Rule30.CompassGrowthCounterRaceMarchGrowth

/-!
Arbitrarily late causal alternatives. At every return the
same raw site is tested by the same PC. On the normal run
the zero resumes growth. Flipping that single site represents
one extra Y unit at the current state, takes the nonzero edge,
and causes the next Y zero and a first stationary detector hit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Stop (detector)
open Beacon (Marker press)

def post (q : Nat) := east q (286*q)
def afterFirst (q : Nat) := east q (286*q+1)
def afterStop (q : Nat) := steps .hold (afterFirst q) 1

structure Fork (w : Watch) (z : Row) (q : Nat) : Prop where
  place : w=mark .east (post q)
  origin : w.place.reader=0
  base : simulation.Rel ⟨.east,2*q,0⟩ z
  next : watch w z 9=mark (.west false) (west false q 0)
  dark : ¬detector.eventually z
  zero : z 8=false
  one : press z 0 8=true
  unchanged : ∀ i : Int,i≠8 → press z 0 i=z i
  injected : simulation.Rel (injection q) (press z 0)
  debit : single (injection q)=remainder q
  written : step (press z 0) 9=true
  half : watch w (press z 0) 1=mark .half (afterFirst q)
  second : simulation.Rel (remainder q) (step (press z 0))
  last : single (remainder q)=halt (2*q)
  stop : watch w (press z 0) 2=mark .stop (afterStop q)
  halted : simulation.Rel (halt (2*q)) (run (press z 0) 2)
  signal : detector.fires (run (press z 0) 16)
  silent : ∀ t<16,¬detector.fires (run (press z 0) t)

variable {x y : Nat}

theorem redirect (h : x<y) (j : Nat) :
    let t := endpoint x (y-x) j
    let z := code.row (input x y)
    Fork (watch boot z t) (run z t) (size (y-x) j) := by
  dsimp only
  rw [encoded]
  obtain ⟨v,a⟩ := returned h j
  let q := size (y-x) j
  let z := run (physical x y) (endpoint x (y-x) j)
  have e : eastAt q q=⟨.east,2*q,0⟩ := by simp [eastAt]
  have g : At ⟨.east,2*q,0⟩ (post q) z := by rw [←e];exact v.current
  obtain ⟨b,c,d,u,l⟩ := altered a
  rw [v.station]
  refine ⟨rfl,?_,.inl ⟨_,g⟩,(easternEnd a q).actual,later (never h) _,b,c,?_,
    .inl ⟨_,.inject a⟩,rfl,d,(forceHalf a q).actual,.inl ⟨_,.remainder a⟩,rfl,?_,
    .inl ⟨afterStop q,.stop ⟨14,?_⟩⟩,u,l⟩
  · change (post q).reader=0
    dsimp [post,east]
    omega
  · intro i hi
    exact if_neg hi
  · change watch (mark .east (east q (286*q))) (press z 0) (1+1)=_
    rw [plus,(forceHalf (z:=z) a q).actual]
    exact (forceStop a q).actual
  rw [←run_add]
  exact u

theorem arbitrarily_late (h : x<y) (b : Nat) :
    let z := code.row (input x y)
    ∃ t q,b<t ∧ b<q ∧ Fork (watch boot z t) (run z t) q := by
  dsimp only
  refine ⟨_,_,?_,?_,redirect h (b+1)⟩
  · have g := late x (y-x) (b+1)
    unfold endpoint
    omega
  suffices ∀n,n<size (y-x) n from Nat.lt_trans (Nat.lt_succ_self b) (this _)
  intro n
  induction n with
  | zero => rw [size];omega
  | succ n ih => rw [size];omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
