import Rule30.TrackChimeFrostPinRule

/-! A binary-only input to the finite product circuit. Holding
the size fixed, arbitrary replacement of the literal input pins
leaves every auxiliary component in the initial row unchanged. -/
namespace Rule30.TrackChime.Frost.Pin
open HiddenTile.Ivy.Fifo (Word line tick)
open Divider (origin)
set_option Elab.async false
set_option maxHeartbeats 500000

def read {p : CTS.Program} (s : Site p) := Grid.heard s.1

def paint {p : CTS.Program} (s : Site p) (v : Bool) : Site p :=
  ({s.1 with bit := v},s.2)

variable (p : CTS.Program) (w : Word)

theorem pins (v : Word) (e : v.length=w.length) (i : Int) :
    paint (seed p w i) (bits p v i)=seed p v i := by
  simp only [paint,seed,start,e]

theorem walls (v : Word) (e : v.length=w.length) (i : Int)
    (l : i≤↑(origin p []) ∨ ↑(origin p w)<i) : seed p w i=seed p v i := by
  have g : origin p v=origin p w := by rw [width p v,width p w,e]
  have h : i≤↑(origin p []) ∨ ↑(origin p v)<i := by omega
  simp only [seed,start,outside _ _ _ l,outside _ _ _ h,e]

theorem observed (t : Nat) (i : Int) :
    read (evolve (seed p w) t i)=Grid.heard (replay p w t i) := by
  cases t with
  | zero =>
    have z := congrArg Grid.heard (common p w i)
    exact z
  | succ t => rw [running];rfl

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ read (evolve (seed p w) t 0)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [observed]
  exact @Grid.repeated p w (layout p w) cut

theorem result :
    (∃t,read (evolve (seed p w) t 0)=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using repeated p w 0

/-- Changing just one raw bit on this fixed table changes eternal
silence into alarms after every finite cutoff. -/
def loop : CTS.Program := ⟨1,by decide,fun _ => [true]⟩

theorem onePin (i : Int) :
    seed loop [true] i=
      if i=↑(origin loop [true]) then paint (seed loop [false] i) true
      else seed loop [false] i := by
  by_cases h : i=↑(origin loop [true])
  · rw [if_pos h,←pins loop [false] [true] rfl i,h]
    have g : bits loop [true] (↑(origin loop [true]))=true := pin loop [true] 0 (by decide)
    rw [g]
  rw [if_neg h]
  apply walls loop [true] [false] rfl
  have := width loop [true]
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem distinction (cut : Nat) :
    (∃t,cut≤t ∧ read (evolve (seed loop [false]) t 0)=true) ∧
      ∀t,read (evolve (seed loop [true]) t 0)=false := by
  constructor
  · exact (repeated _ _ _).mpr ⟨1,rfl⟩
  have g (k : Nat) : line loop [true] k=[true] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tick,ih];rfl
  intro t
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨k,h⟩ := (result _ _).mp ⟨t,e⟩
  change line loop [true] k=[] at h
  rw [g] at h
  contradiction

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,read (evolve (seed Penta.Fixed.source (Penta.Fixed.input q s)) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (result Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ read (evolve (seed Penta.Fixed.source (Penta.Fixed.input q s)) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Pin
