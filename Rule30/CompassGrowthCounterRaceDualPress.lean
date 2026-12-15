import Rule30.CompassGrowthCounterRaceDualControl

/-!
First intervention. Replace only the computed Y selector, leaving
both amount fields and the other sites at that tick untouched.
A forced high preserves every later X test up to and including X zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (terminal Socket lit)
open Stop (detector)
open Select (spin)

def press (y : Nat) (v : Bool) (z : Row) :=
  Growth.replace (run z (clock y)) (terminal (number y)) v

variable {x y i t : Nat} {b v : Bool}

theorem socket (y : Nat) (b v : Bool) :
    Socket (press y v (rail y b)) (number y) ∧
      press y v (rail y b) (terminal (number y))=v :=
  ⟨Stop.Wave.below (cut y b).1 (fun _ h => if_neg (by omega)),by simp [press,Growth.replace]⟩

theorem upperEdge {j : Int} (l : right x+↑(clock y)+↑t<j) :
    run (press y v (board x y b)) t j=run (press y v (rail y b)) t j := by
  apply light_cone
  intro k m _
  simp only [press,Growth.replace,ahead x y b (clock y) (j:=k) (by omega)]

theorem prior (l : clock y+t+16≤change x) :
    lit (run (press y v (board x y b)) t) ↔ lit (run (press y v (rail y b)) t) := by
  rw [lit,lit,upperEdge (by unfold right;omega),upperEdge (by unfold right;omega),
    upperEdge (by unfold right;omega),upperEdge (by unfold right;omega)]

theorem forceLow (l : y≤x) (b : Bool) :
    Queue.Flare.first (press y false (board x y b)) (due y-clock y) := by
  have u := order l
  have p : clock y+(due y-clock y)+16≤change x := by unfold due change;omega
  have h := (socket y b false).1.sent (socket y b false).2
  rw [show 26*(number y+1)=due y-clock y by unfold number due;omega] at h
  exact ⟨(prior p).mpr h.1,fun t r f => h.2 t r ((prior (by omega)).mp f)⟩

theorem protectedX (l : clock y+t≤change x) {j : Int} (u : j≤17) :
    run (press y true (board x y b)) t j=run (lower x) (clock y+t) j := by
  have q := room y
  induction t generalizing j with
  | zero =>
    rw [run,press,Growth.replace,if_neg (by unfold terminal Queue.Flare.gate number;omega),
      Nat.add_zero]
    apply agreeLow l _ u
    intro k a i e
    exact waiting a (by unfold gate Queue.Flare.gate number;omega)
  | succ t ih =>
    by_cases a : right x+↑(clock y)+↑(t+1:Nat)<j
    · rw [upperEdge a,protectedTop (socket y b true).1 (socket y b true).2 _ (by omega),
        under _ (by omega)]
    have r : j≤13 := by unfold right at a;omega
    rw [run,Nat.add_succ,run,step,step,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]

theorem beforeX (l : clock y+t≤change x) :
    ¬lit (run (press y true (board x y b)) t) := by
  intro r
  by_cases p : clock y+t+16≤change x
  · exact (socket y b true).1.silent (socket y b true).2 ⟨_,(prior p).mp r⟩
  rw [lit,protectedX l (by decide),protectedX l (by decide),
    protectedX l (by decide),protectedX l (by decide)] at r
  exact dark x (t:=clock y+t) (d:=change x-(clock y+t)) (by omega) (by omega) r

theorem atX (l : y≤x) (b : Bool) :
    let z := run (press y true (board x y b)) (change x-clock y)
    Socket z 0 ∧ z 13=out (phase x) := by
  have a := order l
  have u : clock y+(change x-clock y)=change x := by unfold change;omega
  constructor
  · apply Stop.Wave.below high.live
    intro j h
    change j<13 at h
    rw [protectedX (Nat.le_of_eq u) (by omega),u,complete,target,Growth.replace,if_neg (by omega)]
  rw [protectedX (Nat.le_of_eq u) (by decide),u,arrived]

def drainRow (x y i : Nat) (b : Bool) :=
  run (press y true (board x y b)) (xTime i-clock y)

theorem postX (g : y≤i) (a : i≤x) (b : Bool) :
    PinsX (drainRow x y i b) (decide (i≠x)) (decide (i=x) && !out (phase i)) := by
  have u := order g
  have v := order a
  have h : clock y+(xTime i-clock y)=xTime i := by unfold xTime;omega
  apply localX a
  intro j l
  rw [drainRow,protectedX (by rw [h];unfold change xTime;omega) l,h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
