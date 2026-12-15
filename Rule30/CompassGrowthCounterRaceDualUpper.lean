import Rule30.CompassGrowthCounterRaceDualStrip

/-!
The upper field starts with 22 identities. At each doubling
boundary put one complement followed by identities. The literal
selector on the initial row is the only variable in the field
besides its length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit terminal Socket)
open Stop (detector)
open Select (spin)

def number (i : Nat) := 8*clock i
def gate (i : Nat) := Queue.Flare.gate (number i)
def commands : Nat → List Pins
  | 0 => passes 22
  | i+1 => commands i ++ flip::passes (clock i-1)

def rail (y : Nat) (b : Bool) := Line.seed (commands y) b
def board (x y : Nat) (b : Bool) : Row := fun j =>
  if j<0 then lower x j else rail y b j

theorem ticks (y : Nat) : (commands y).length=clock y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have h := room y
    simp [commands,passes,ih,next];omega

theorem base (y : Nat) : station (commands y)=number y := by
  rw [station,ticks];rfl

theorem pointAt (y : Nat) : firstSite (commands y)=13+105*↑(clock y) := by
  rw [(geometry _).1,ticks]

theorem through (k : Nat) (v : Bool) : eval (passes k) v=v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show passes (k+1)=keep::passes k by rw [passes,passes,List.replicate_succ],eval]
    rw [show keep.apply v=v by cases v <;> rfl,ih]

theorem concat (ps qs : List Pins) (v : Bool) : eval (ps++qs) v=eval qs (eval ps v) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,eval,eval,ih]

theorem result (y : Nat) (b : Bool) : eval (commands y) b=spin b y := by
  induction y with
  | zero => exact through 22 b
  | succ y ih =>
    rw [commands,concat,eval,through,ih,spin]
    cases spin b y <;> rfl

variable (x y : Nat) (b : Bool)

theorem cut : Socket (run (rail y b) (clock y)) (number y) ∧
    run (rail y b) (clock y) (terminal (number y))=spin b y := by
  obtain ⟨g,h⟩ := (placed (commands y) b).flow
  rw [loaded,result,ticks,base] at h
  rw [ticks,base] at g
  exact ⟨g.socket,h⟩

theorem ahead (t : Nat) {j : Int} (g : right x+↑t<j) :
    run (board x y b) t j=run (rail y b) t j := by
  apply light_cone
  intro k l _
  rw [board]
  split
  · rename_i h
    have f := under x (t:=0) (j:=k) (by omega)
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
    detector.fires (run (rail y b) (due y)) ∧
      ∀ t<due y,¬detector.fires (run (rail y b) t) := by
  rw [show due y=209*(commands y).length+26 by rw [ticks];unfold due;omega]
  exact Line.timing _ _ ((result y b).trans h)

theorem held (h : spin b y=true) : ¬detector.eventually (rail y b) := by
  rw [rail,Line.launch,result,h]
  decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
