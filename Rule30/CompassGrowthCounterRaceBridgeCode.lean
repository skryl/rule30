import Rule30.CompassGrowthCounterRaceBridgeContact

/-!
One fixed finite interval for all X,Y≤m. The two padded
operands are encoded separately, even off the X≤Y promise.
The left exterior is fixed because the variable release
times differ by multiples of 143.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Queue.Tower.Sentry.Canal
open ForwardLoom

def wallAt (m x : Nat) := Balance.border (Relay.tape (budget m)) (Relay.guards (budget m))
  -32*↑(release m x)
def western (m x : Nat) := Balance.phase0 (Relay.tape (budget m)) (Relay.guards (budget m))
  -71*↑(release m x)
def edge (m : Nat) := wallAt m m-((western m m-47)%143)
def width (m : Nat) := (port m+435+429*↑m-edge m).toNat

variable {m x y : Nat}

theorem wall (l : x≤m) : Queue.Flare.Base (physical m x y) (edge m) 47 := by
  have a := (stage (m:=m) (Nat.le_refl x)).1
  have f : Queue.Flare.Base (run (physical m x x) (release m x))
      (Balance.border (Relay.tape (budget m)) (Relay.guards (budget m)))
      (Balance.phase0 (Relay.tape (budget m)) (Relay.guards (budget m))) := by
    intro i hi
    have ip : i<Relay.point (budget m) := by
      have := (Relay.geometry (budget m)).1
      unfold Balance.border at hi
      omega
    rw [a i ip];exact Balance.base _ _ _ i hi
  have g : Queue.Flare.Base (physical m x x) (wallAt m x) (western m x) := Queue.Flare.Back.past f
  intro i h
  have k : i<port m := by
    have := (Relay.geometry (budget m)).1
    unfold edge wallAt Balance.border at h
    unfold port Relay.port
    omega
  unfold edge at h ⊢
  rw [(separate m x y x x i).1 k,g i (by unfold wallAt release launch turn at *;omega)]
  apply Queue.Flare.same
  unfold wallAt western release launch turn
  omega

theorem east (a : y≤m) (i : Int) (l : edge m+↑(width m)≤i) : physical m x y i=false := by
  have h : port m+435+429*↑y≤i := by unfold width at l;omega
  rw [physical,if_neg (by omega),sky,shift]
  have quiet (d : Nat) : run Queue.Flare.Back.blank d=Queue.Flare.Back.blank := by
    induction d with
    | zero => rfl
    | succ d ih => rw [run,ih];rfl
  rw [show false=run Queue.Flare.Back.blank 288 (i-port m+13) by rw [quiet];rfl]
  apply light_cone
  intro j g _
  rw [upper,if_neg (by unfold head;omega),decide_eq_false (by unfold head;omega)]
  rfl

def slots (m x : Nat) := List.replicate x true++List.replicate (m-x) false
def input (m x y : Nat) := Pulse.pack (slots m x) (slots m y)

def layout (m x y : Nat) (a : x≤m) (b : y≤m) : Sluice.Strip :=
  ⟨physical m x y,edge m,width m,wall a,east b⟩

def paint (w : Pulse.Word) :=
  let u := Pulse.parse w
  layout (max u.1.length u.2.length) (u.1.count true) (u.2.count true)
    (Nat.le_trans List.count_le_length (Nat.le_max_left _ _))
    (Nat.le_trans List.count_le_length (Nat.le_max_right _ _))

def code := Sluice.Strip.code paint

theorem size (l : x≤m) : (slots m x).length=m := by simp [slots,Nat.add_sub_of_le l]

theorem weight (m x : Nat) : (slots m x).count true=x := by simp [slots,List.count_replicate]

theorem parse (a : x≤m) (b : y≤m) : paint (input m x y)=layout m x y a b := by
  simp only [paint,input,Pulse.parsed,size a,size b,weight,Nat.max_self]

theorem encoded (a : x≤m) (b : y≤m) : code.row (input m x y)=physical m x y := by
  rw [code,Sluice.Strip.encoded,parse a b];rfl

theorem footprint (a : x≤m) (b : y≤m) : (input m x y).length=3*m+1 ∧
    code.start (input m x y)=edge m ∧ (code.data (input m x y)).length=width m := by
  have g (u v : Pulse.Word) : (Pulse.pack u v).length=2*u.length+1+v.length := by
    induction u with
    | nil => simp [Pulse.pack,Nat.add_comm]
    | cons c w ih => simp only [Pulse.pack,List.length_cons,ih];omega
  refine ⟨by rw [input,g,size a,size b];omega,?_⟩
  change (paint (input m x y)).low=_ ∧ _
  rw [code,Sluice.Strip.width,parse a b]
  exact ⟨rfl,rfl⟩

theorem disjoint {x' y' : Nat} (a : x≤m) (b : y≤m) (c : x'≤m) (d : y'≤m) (j : Int) :
    (j<port m → code.row (input m x y) j=code.row (input m x y') j) ∧
    (port m≤j → code.row (input m x y) j=code.row (input m x' y) j) := by
  rw [encoded a b,encoded a d,encoded c b]
  exact separate ..

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
