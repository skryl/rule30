import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlyResult

/-!
Sample only site 8, once per tick. An eleven-bit temporal
word identifies both command openings. The head is the
complement of its fifth bit. Four consecutive ones at the
same site are the empty signal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Queue.Flare (bit)
open Center.Reverse (word)

abbrev Signal := Nat → Bool
def column (r : Nat → Row) : Signal := fun t => r t 8
def line (z : Row) := column (run z)

def pack (f : Signal) (t : Nat) :=
  word (fun j => f (t+j.toNat)) 0 11

def event (v : Nat) := v.testBit 7 && v.testBit 8 && v.testBit 9 && v.testBit 10

def classify (v : Nat) : Nat :=
  if event v then 3
  else if v=197 ∨ v=293 ∨ v=285 ∨ (v &&& 1599)=16 then 1
  else if v=98 ∨ (v &&& 1023)=146 ∨ (v &&& 1023)=142 ∨ (v &&& 1823)=8 then 2
  else 0

def gate (f : Signal) (t : Nat) := classify (pack f t)
def headBit (f : Signal) (t : Nat) := !(pack f t).testBit 4
def four (f : Signal) (t : Nat) := f t && f (t+1) && f (t+2) && f (t+3)
def phaseGate (p : Nat) := if p=5 then 1 else if p=6 then 2 else 0
def regular (f : Signal) (t : Nat) := gate f t=phaseGate (t%11) ∧ four f t=false
def quiet (f : Signal) := ∀t,four f t=false
def first (f : Signal) (d : Nat) := four f d=true ∧ ∀t<d,four f t=false
def cyclic (t : Nat) := bit (20+39*↑t)

variable {f g : Signal} {t p u : Nat}

theorem digit (f : Signal) (t : Nat) {j : Nat} (l : j<11) :
    (pack f t).testBit j=f (t+j) := by
  rw [pack,Center.word_bit _ _ l]
  simp

theorem head_at (f : Signal) (t : Nat) : headBit f t=(!(f (t+4))) := by
  rw [headBit,digit _ _ (by decide)]

theorem ringing (f : Signal) (t : Nat) : gate f t=3 ↔ four f (t+7)=true := by
  have e : event (pack f t)=four f (t+7) := by
    rw [event,four,digit _ _ (by decide),digit _ _ (by decide),digit _ _ (by decide),
      digit _ _ (by decide)]
  rw [gate,classify,e]
  split
  · simp_all
  split <;> simp_all
  split <;> simp_all

theorem agreement (h : ∀j<11,f (t+j)=g (u+j)) :
    gate f t=gate g u ∧ four f t=four g u := by
  constructor
  · apply congrArg classify
    apply Center.words_equal
    intro j l
    simpa using h j l
  simp only [four,show f t=g u by simpa using h 0 (by decide),
    h 1 (by decide),h 2 (by decide),h 3 (by decide)]

theorem match_at (h : ∀j<11,f (t+j)=g (u+j)) (a : t%11=u%11)
    (b : regular g u) : regular f t := by
  obtain ⟨p,q⟩ := agreement h
  rw [regular,p,q,a]
  exact b

theorem prior (h : regular f t) : four f (t+7)=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  have q := (ringing f t).mpr a
  rw [h.1,phaseGate] at q
  split at q <;> first | contradiction | split at q <;> contradiction

theorem standard (h : ∀j<11,f (t+j)=cyclic (t+j)) : regular f t := by
  refine match_at (g:=cyclic) (u:=t%11) ?_ (by omega) ?_
  · intro j l
    rw [h j l,cyclic,cyclic]
    apply Queue.Flare.same;omega
  exact (by unfold regular;decide +kernel : ∀p : Fin 11,regular cyclic p.val)
    ⟨t%11,by omega⟩

theorem translate (h : ∀j,f j=g (u+j)) (t : Nat) :
    gate f t=gate g (u+t) ∧ four f t=four g (u+t) := by
  apply agreement
  intro j _
  rw [h,Nat.add_assoc]

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
