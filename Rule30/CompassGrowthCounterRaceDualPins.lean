import Rule30.CompassGrowthCounterRaceDualResult

/-!
All X tests use the same five adjacent sites. The first and third
cells are inverted and written at 11 and 13. The latter input can
be changed without affecting any other cell on the following row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit)
open Stop (detector)

def yTime (i : Nat) := 209*clock i+25
def xTime (i : Nat) := 209*clock i+54
def rowY (x y : Nat) (b : Bool) (i : Nat) := run (board x y b) (yTime i)
def rowX (x y : Nat) (b : Bool) (i : Nat) := run (board x y b) (xTime i)
def xZero (z : Row) := step z 11
def xNext (z : Row) := step z 13

structure PinsX (z : Row) (p q : Bool) : Prop where
  a : z 10=p
  b : z 11=true
  c : z 12=q
  d : z 13=true
  e : z 14=false

variable {x y i : Nat} {b : Bool}

theorem localX (a : i≤x) {z : Row} (u : ∀ j≤17,z j=run (lower x) (xTime i) j) :
    PinsX z (decide (i≠x)) (decide (i=x) && !out (phase i)) := by
  by_cases r : i=x
  · subst i
    have f (j : Int) (m : 10≤j) (w : j≤14) :
        z j=cell (out (phase x)) 1 (16-j).toNat := by
      rw [u _ (by omega)]
      have g := trace x (t:=xTime x) (d:=1) (by decide) (by rfl) (16-j).toNat (by omega)
      rwa [show (17:Int)-↑(1:Nat)-↑(16-j).toNat=j by omega] at g
    constructor <;> rw [f _ (by decide) (by decide)] <;> cases out (phase x) <;> simp <;> decide +kernel
  have d := twice (show i<x by omega)
  have k := room i
  have f (j : Int) (m : 10≤j) (w : j≤14) :
      z j=bit (12-39+j) := by
    rw [u _ (by omega),under _ (by unfold right xTime change;omega),periodic]
    apply Queue.Flare.same
    unfold xTime clock
    omega
  constructor <;> rw [f _ (by decide) (by decide)] <;> simp [r] <;> decide +kernel

theorem xs (a : i≤x) (h : Continues i y b) :
    PinsX (rowX x y b i) (decide (i≠x)) (decide (i=x) && !out (phase i)) := by
  have l : xTime i≤change x := by have f := order a;unfold xTime change;omega
  have u (j : Int) (p : j≤17) :
      rowX x y b i j=run (lower x) (xTime i) j :=
    agreeLow l (fun _ t _ q => baseAt h (by unfold xTime at t;unfold change;omega) q) p
  exact localX a u

theorem PinsX.write {z : Row} {p q : Bool} (f : PinsX z p q) :
    xZero z=(!p) ∧ xNext z=(!q) := by
  change localRule (z 10) (z 11) (z 12)=_ ∧ localRule (z 12) (z 13) (z 14)=_
  simp [localRule,f.a,f.b,f.c,f.d,f.e]

theorem PinsX.change {z : Row} {p q : Bool} (f : PinsX z p q) (v : Bool) :
    step (Growth.replace z 12 v)=Growth.replace (step z) 13 (!v) := by
  funext j
  by_cases s : 11≤j ∧ j≤13
  · rcases show j=11 ∨ j=12 ∨ j=13 by omega with rfl|rfl|rfl <;>
      simp [step,Growth.replace,localRule,f.b,f.d]
  rw [Growth.replace,if_neg (by omega),step,step,Growth.replace,if_neg (by omega),
    Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega)]

theorem writeX (a : i≤x) (h : Continues i y b) :
    xZero (rowX x y b i)=decide (i=x) ∧
    xNext (rowX x y b i)=(if i=x then out (phase i) else true) := by
  have f := (xs a h).write
  by_cases l : i=x <;> simp_all

theorem PinsX.forced {z : Row} {p q : Bool} (f : PinsX z p q)
    (g : Queue.Flare.Socket (step z) 0) (h : ¬detector.fires z) (v : Bool) :
    let y := Growth.replace z 12 v
    (detector.eventually y ↔ v=true) ∧ (v=true → Queue.Flare.first y 27) := by
  dsimp only
  have a : Queue.Flare.Socket (step (Growth.replace z 12 v)) 0 := by
    apply Stop.Wave.below g
    intro j l
    change j<13 at l
    rw [f.change,Growth.replace,if_neg (by omega)]
  have u : step (Growth.replace z 12 v) 13=(!v) := by
    rw [f.change,Growth.replace,if_pos rfl]
  have r : ¬Queue.Flare.lit (Growth.replace z 12 v) := by
    rw [Stop.fires,Queue.Flare.lit] at h
    simpa [Queue.Flare.lit,Growth.replace] using h
  cases v
  · refine ⟨iff_of_false ?_ (by decide),fun e => by contradiction⟩
    rintro ⟨s,w⟩
    cases s with
    | zero => exact r ((Stop.fires _).mp w)
    | succ s =>
      rw [Nat.add_comm,run_add,Stop.fires] at w
      exact a.silent u ⟨s,w⟩
  have m : Queue.Flare.first (run (Growth.replace z 12 true) 1) 26 := a.sent u
  have c := m.shift (fun j l => by rw [show j=0 by omega]; exact r)
  exact ⟨iff_of_true ⟨27,(Stop.fires _).mpr c.1⟩ rfl,fun _ => c⟩

theorem editX (h : Continues x y b) (v : Bool) :
    let z := Growth.replace (rowX x y b x) 12 v
    (detector.eventually z ↔ v=true) ∧ (v=true → Queue.Flare.first z 27) :=
  (xs (Nat.le_refl x) h).forced (installed h).1
    (quiet h (t:=xTime x) (by unfold xTime change;omega)) v

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
