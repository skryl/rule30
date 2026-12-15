import Rule30.CompassGrowthCounterRaceEdit

/-!
Replace the independent upper pulse by a serial selector. Every
positive Y test has a fresh physical flip. The actual terminal
either releases or suppresses the pulse entering the X comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (bit terminal Socket)
open Stop (detector)

def clock (i : Nat) := 26*(i+1)
def scale (i : Nat) := 19*(i+1)
def number (i : Nat) := 8*clock i
def gate (i : Nat) := Queue.Flare.gate (number i)

def segments : Nat → List Pins
  | 0 => []
  | i+1 => segments i ++ flip::passes 25

def commands (y : Nat) := passes 26 ++ segments y

def spin (b : Bool) : Nat → Bool
  | 0 => b
  | i+1 => !(spin b i)

def rail (y : Nat) (b : Bool) := Line.seed (commands y) b

def board (x y : Nat) (b : Bool) : Row := fun i =>
  if i<0 then Race.lower (scale x) i else rail y b i

theorem add (i k : Nat) : segments (i+k)=segments i++segments k := by
  induction k with
  | zero => simp [segments]
  | succ k ih => rw [Nat.add_succ,segments,segments,ih,List.append_assoc]

theorem size (y : Nat) : (segments y).length=26*y := by
  induction y with
  | zero => rfl
  | succ y ih => simp [segments,ih,passes];omega

theorem ticks (y : Nat) : (commands y).length=clock y := by
  simp [commands,passes,size,clock];omega

theorem base (y : Nat) : station (commands y)=number y := by
  rw [station,ticks];rfl

theorem pointAt (y : Nat) : firstSite (commands y)=13+105*↑(clock y) := by
  rw [(geometry _).1,ticks]

theorem result (y : Nat) (b : Bool) : eval (commands y) b=spin b y := by
  induction y with
  | zero => cases b <;> rfl
  | succ y ih =>
    have g (ps qs : List Pins) (v : Bool) : eval (ps++qs) v=eval qs (eval ps v) := by
      induction ps generalizing v with
      | nil => rfl
      | cons p ps ih => rw [List.cons_append,eval,eval,ih]
    rw [commands,segments,←List.append_assoc,g,show passes 26++segments y=commands y by rfl,ih,spin]
    cases spin b y <;> rfl

variable (x y : Nat) (b : Bool)

theorem cut : Socket (run (rail y b) (clock y)) (number y) ∧
    run (rail y b) (clock y) (terminal (number y))=spin b y := by
  obtain ⟨g,h⟩ := (placed (commands y) b).flow
  rw [loaded,result,ticks,base] at h
  rw [ticks,base] at g
  exact ⟨g.socket,h⟩

theorem ahead (t : Nat) {j : Int} (g : right (scale x)+↑t<j) :
    run (board x y b) t j=run (rail y b) t j := by
  apply light_cone
  intro k l _
  rw [board]
  split
  · rename_i h
    have f := (under (scale x)).2 0 (Nat.zero_le _) k (by omega)
    rw [run,run] at f
    rw [f,rail,Line.lower _ _ _ (by omega)]
    rfl
  rfl

theorem separate (x' y' : Nat) (c : Bool) (i : Int) :
    (i<0 → board x y b i=board x y' c i) ∧ (0≤i → board x y b i=board x' y b i) :=
  ⟨fun h => by simp [board,h],fun h => by simp [board,Int.not_lt.mpr h]⟩

theorem isolated (v : Bool) : board x y v=
    Growth.replace (board x y b) (firstSite (commands y)) v := by
  funext j
  by_cases e : j<0
  · rw [Growth.replace,if_neg (by rw [pointAt];omega),board,board,if_pos e,if_pos e]
  simp only [board,if_neg e,rail,Growth.replace]
  exact congrFun (Line.isolated (commands y) b v) j

theorem sent (h : spin b y=false) :
    detector.fires (run (rail y b) (due (scale y))) ∧
      ∀ t<due (scale y),¬detector.fires (run (rail y b) t) := by
  rw [show due (scale y)=209*(commands y).length+26 by rw [ticks];unfold due scale clock;omega]
  exact Line.timing _ _ ((result y b).trans h)

theorem held (h : spin b y=true) : ¬detector.eventually (rail y b) := by
  rw [rail,Line.launch,result,h]
  decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
