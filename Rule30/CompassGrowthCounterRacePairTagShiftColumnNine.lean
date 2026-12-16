import Rule30.CompassGrowthCounterRacePairTagShiftColumnSteady

/-!
Two nine-sample receivers. The first reports three ticks after
the ordinary read. The second takes three more ticks and keeps
the four-one alarm. Both observers use only the fixed site 8.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Center.Reverse (word)

def nine (f : Signal) (t : Nat) :=
  word (fun j => f (t+j.toNat)) 0 9

def quick (v : Nat) :=
  if v/2=165 then 3
  else if v=416 ∨ v=394 ∨ v=74 ∨ v=58 then 1
  else if v=208 ∨ v=197 ∨ v=293 ∨ v=285 then 2
  else 0

def compact (v : Nat) :=
  if v/32=15 then 3
  else if v=52 ∨ v=49 ∨ v=73 ∨ v=71 then 1
  else if v=24 ∨ (v &&& 255)=36 ∨ v=26 ∨ (v &&& 255)=35 then 2
  else 0

def mode (slow : Bool) (v : Nat) := if slow then compact v else quick v
def offset (slow : Bool) := if slow then 3 else 0
def delay (slow : Bool) := if slow then 6 else 3

def pulseAt (slow : Bool) (f : Signal) (t : Nat) :=
  mode slow (nine f (t+offset slow))

def valueAt (slow : Bool) (f : Signal) (t : Nat) :=
  !(nine f (t+offset slow)).testBit (5-offset slow)

def token (slow : Bool) (f : Signal) (t : Nat) : Token :=
  match pulseAt slow f t with
  | 1 => .firstRead (valueAt slow f t)
  | 2 => .secondRead (valueAt slow f t)
  | 3 => .empty
  | _ => .idle

def paired (f : Signal) (t : Nat) (q : Nat) :=
  pulseAt false f t=q ∧ pulseAt true f t=q

def beat (t : Nat) := if t%11=4 then 1 else if t%11=5 then 2 else 0
def normal (f : Signal) (t : Nat) := paired f t (beat t)

variable {f g : Signal} {t u q : Nat}

theorem nine_digit (f : Signal) (t : Nat) {i : Nat} (l : i<9) :
    (nine f t).testBit i=f (t+i) := by
  rw [nine,Center.word_bit _ _ l]
  simp

theorem polarity (slow : Bool) (f : Signal) (t : Nat) :
    valueAt slow f t=(!(f (t+5))) := by
  unfold valueAt
  cases slow <;> rw [nine_digit _ _ (by decide)] <;> rfl

theorem paired.atMode (a : paired f t q) (slow : Bool) : pulseAt slow f t=q := by
  cases slow
  · exact a.1
  exact a.2

theorem nine_equal (a : ∀i<9,f (t+i)=g (u+i)) : nine f t=nine g u := by
  apply Center.words_equal
  intro i l
  simpa using a i l

theorem paired.matching (b : paired g u q) (a : ∀i<12,f (t+i)=g (u+i)) : paired f t q := by
  have h (slow : Bool) : pulseAt slow f t=q := by
    rw [←b.atMode slow,pulseAt,pulseAt]
    apply congrArg (mode slow)
    apply nine_equal
    intro i l
    rw [Nat.add_assoc,Nat.add_assoc,a _ (by cases slow <;> unfold offset <;> simp <;> omega)]
  exact ⟨h false,h true⟩

theorem normal.matching (b : normal g u) (e : t%11=u%11)
    (a : ∀i<12,f (t+i)=g (u+i)) : normal f t := by
  have h : beat t=beat u := by rw [beat,beat,e]
  rw [normal,h]
  exact paired.matching b a

theorem normal_periodic (a : ∀i<12,f (t+i)=cyclic (t+i)) : normal f t := by
  have b := (by unfold normal paired;decide +kernel : ∀j : Fin 11,normal cyclic j.val)
    ⟨t%11,by omega⟩
  apply normal.matching b (by dsimp;omega)
  intro i l
  rw [a _ l,cyclic,cyclic]
  apply Queue.Flare.same
  dsimp only;omega

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
