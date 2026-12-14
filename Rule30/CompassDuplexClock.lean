import Rule30.CompassDuplexRail

/-!
The opposite exterior. Alternating the eight- and ten-tick
processors gives an 18-phase stationary clock. Starting 40
sites inside it, a shift by 218 sites changes the phase by ten.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex.Clock
open Quick.Decade (Rail Pair push pull pairs)

def initial := 0x1ff7f
def turn (v : Nat) := ((v >>> 1) &&& 131071) ||| ((v &&& 1) <<< 17)

def column : Nat → Nat × Nat
  | 0 => (initial,0)
  | k+1 =>
    let p := column k
    (turn p.1 ^^^ (p.1 ||| p.2),p.1)

def field (t k : Nat) : Pair :=
  ((column k).1.testBit (t%18),(column k).2.testBit (t%18))

def wall (t : Nat) : Rail := fun k => (field t k).1
def clock (t : Nat) := initial.testBit (t%18)

private theorem bit (v t : Nat) :
    (turn v).testBit (t%18)=v.testBit ((t+1)%18) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 131071=2^17-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%18<17
  · simp [h,show ¬17≤t%18 by omega,show 1+t%18=(t+1)%18 by omega]
  simp [show t%18=17 by omega,show (t+1)%18=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (wall (t+1) i) (field t i) := by
  simp only [field,column,Nat.testBit_xor,Nat.testBit_or,bit,wall,push,localRule]

theorem restore (t : Nat) : pull (wall (t+1)) (clock t,false)=wall t := by
  have e : field t 0=(clock t,false) := by simp [field,column,clock]
  have h (i : Nat) : pairs (wall (t+1)) (clock t,false) i=field t i := by
    induction i with
    | zero => exact e.symm
    | succ i ih => rw [pairs,backward t i,ih]
  funext i
  exact congrArg Prod.fst (h i)

theorem phase {t u : Nat} (h : t%18=u%18) : wall t=wall u := by
  funext i
  rw [wall,wall,field,field,h]

set_option maxRecDepth 5000 in
private theorem shift (t i : Nat) :
    field (t+10) (40+i+218)=field t (40+i) := by
  induction i generalizing t with
  | zero =>
    have e : ∀ u : Fin 18, field (u.val+10) (40+0+218)=field u.val (40+0) :=
      by decide +kernel
    have q := e ⟨t%18,by omega⟩
    simp only [field,Nat.mod_mod,show (t%18+10)%18=(t+10)%18 by omega] at q
    exact q
  | succ i ih =>
    rw [← Nat.add_assoc,Nat.succ_add,backward,backward t (40+i),ih,wall,
      show t+10+1=t+1+10 by omega,ih]
    rfl

theorem skew (t i : Nat) : wall (t+10) (40+i+218)=wall t (40+i) :=
  congrArg Prod.fst (shift t i)

theorem many (t i n : Nat) : wall (t+10*n) (40+i+218*n)=wall t (40+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc, Nat.add_assoc 40 i,
      skew,← Nat.add_assoc]
    exact ih

theorem space (t i : Nat) (hi : 40≤i) : wall t (i+1962)=wall t i := by
  have e := many t (i-40) 9
  rw [phase (t:=t+10*9) (u:=t) (by omega),show 40+(i-40)=i by omega] at e
  exact e

theorem spin (n i : Nat) : wall (310*n) (40+i+872*n)=wall 0 (40+i) := by
  have e := many 0 i (4*n)
  rw [phase (t:=0+10*(4*n)) (u:=310*n) (by omega),show 218*(4*n)=872*n by omega] at e
  exact e

theorem inverse (t i : Nat) :
    wall (t+17) (40+i+218)=wall (t+7) (40+i) := skew (t+7) i

theorem reversed (n i : Nat) :
    wall (7*(310*n)) (40+i+218*n)=wall 0 (40+i) := by
  rw [phase (t:=7*(310*n)) (u:=0+10*n) (by omega),many]

end Rule30.Rotor.Front.Pair.Compass.Duplex.Clock
