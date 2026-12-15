import Rule30.CompassGrowthCounterRaceRelayRead

/-!
One finite interval per padded length. The first input bit
is the units digit and the remaining bits give pairs in
unary. The receiver reads only the total padded length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Queue.Tower.Sentry.Canal
open ForwardLoom
open Scale (detector)

def low (m : Nat) := Balance.border (tape m) (guards m)-32*↑(horizon m)
def west (m : Nat) := Balance.phase0 (tape m) (guards m)-71*↑(horizon m)
def edge (m : Nat) := low m-((west m-47)%143)
def width (m : Nat) := (point m+↑(horizon m)+7-edge m).toNat

variable {m n : Nat} {b : Bool}

theorem wall (h : n≤m) :
    Queue.Flare.Base (physical m n b) (edge m) 47 := by
  have q := (stage h (ready m n b)).1
  have f : Queue.Flare.Base (run (physical m n b) (horizon m))
      (Balance.border (tape m) (guards m)) (Balance.phase0 (tape m) (guards m)) := by
    intro i l
    have ip : i<point m := by
      have := (geometry m).1
      unfold Balance.border at l
      omega
    rw [q i ip]
    exact Balance.base _ _ _ i l
  have g : Queue.Flare.Base (physical m n b) (low m) (west m) := Queue.Flare.Back.past f
  intro i l
  unfold edge at l ⊢
  rw [g _ (by omega)]
  exact Queue.Flare.same (by omega)

theorem blank (i : Int) (l : edge m+↑(width m)≤i) : physical m n b i=false := by
  have e : port m n+7≤i := by
    unfold width at l
    unfold port travel
    omega
  have z : ray m n+↑(0:Nat)<i := by unfold ray;omega
  change run (physical m n b) 0 i=false
  rw [upper _ _ _ _ (by omega) _ z,run,base,beacon,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 42<2^6)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def layout (m n : Nat) (h : n≤m) (b : Bool) : Sluice.Strip :=
  ⟨physical m n b,edge m,width m,wall h,blank⟩

def paint : List Bool → Sluice.Strip
  | [] => layout 0 0 (by omega) true
  | u::w => layout w.length (w.count true) List.count_le_length (!u)

def code := Sluice.Strip.code paint
def input (m n : Nat) (b : Bool) := (!b)::(List.replicate n true++List.replicate (m-n) false)

theorem parse (h : n≤m) : paint (input m n b)=layout m n h b := by
  have q : (List.replicate n true++List.replicate (m-n) false).count true=n := by
    simp [List.count_replicate]
  have z : (List.replicate n true++List.replicate (m-n) false).length=m := by
    simp [Nat.add_sub_of_le h]
  simp only [input,paint,z,q,Bool.not_not]

theorem encoded (h : n≤m) : code.row (input m n b)=physical m n b := by
  rw [code,Sluice.Strip.encoded,parse h];rfl

theorem footprint (h : n≤m) : (input m n b).length=m+1 ∧
    code.start (input m n b)=edge m ∧ (code.data (input m n b)).length=width m := by
  refine ⟨by simp [input,Nat.add_sub_of_le h],?_⟩
  change (paint (input m n b)).low=_ ∧ _
  rw [code,Sluice.Strip.width,parse h]
  exact ⟨rfl,rfl⟩

theorem report_eq (h : n≤m) (t : Nat) :
    detector.fires (run (code.row (input m n b)) t) ↔ t=report m ∧ b=true := by
  rw [encoded h,exact _ _ _ h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
