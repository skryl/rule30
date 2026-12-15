import Rule30.WatchRanks

/-!
A period-533 spatial and period-13 temporal medium. A copy 41
sites to the west leads the current copy by one tick. The pair 01
is forbidden at every intact copy.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def clock (t : Nat) := (0x13d6:Nat).testBit (t%13)
def turn (w : Nat) := ((w >>> 1) &&& 4095) ||| ((w &&& 1) <<< 12)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2), p.1)
def column : Nat → Nat × Nat
  | 0 => (0x13d6,0x1290)
  | i+1 => inverse (column i)

def field (t i : Nat) : Watched.Control.Pair :=
  ((column i).1.testBit (t%13),(column i).2.testBit (t%13))
def ground (t i : Nat) := (field t i).1

def Lower (x : Row) (b : Int) (t : Nat) := ∀ i : Nat, x (b-↑i)=ground t i
def hit (x : Row) (b : Int) := x b=false ∧ x (b+1)=true

def First (x : Row) (b : Int) (t : Nat) :=
  hit (run x t) b ∧ ∀ u<t, ¬hit (run x u) b

theorem atZero (x : Row) : Watched.alarm.fires x ↔ hit x 0 := Watched.alarm_iff _

theorem periodic (i : Nat) : column (i+533)=column i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Nat.succ_add,column,ih,column]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%13)=w.testBit ((t+1)%13) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 4095=2^12-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%13<12
  · simp [h,show ¬12≤t%13 by omega,show 1+t%13=(t+1)%13 by omega]
  simp [show t%13=12 by omega,show (t+1)%13=0 by omega]

theorem back (t i : Nat) :
    field t (i+1)=Watched.Control.push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,Watched.Control.push,localRule]

theorem skew (t i : Nat) : field t (i+41)=field (t+1) i := by
  induction i generalizing t with
  | zero =>
    have a : ∀ j : Fin 13, field j.val 41=field (j.val+1) 0 := by decide +kernel
    have b := a ⟨t%13,by omega⟩
    simp only [field,Nat.mod_mod,show (t%13+1)%13=(t+1)%13 by omega] at b
    exact b
  | succ i ih =>
    rw [Nat.succ_add,back,back (t+1) i,ih,ground,ih]
    rfl

private theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem center (t : Nat) :
    ground t 1=localRule (clock (t+1)) (clock t) false := by
  have a : ∀ p : Fin 13,
      ground p.val 1=localRule (clock (p.val+1)) (clock p.val) false := by decide +kernel
  have b := a ⟨t%13,by omega⟩
  simp only [clock,ground,field,Nat.mod_mod,show (t%13+1)%13=(t+1)%13 by omega] at b
  exact b

variable {x : Row} {b : Int} {t u : Nat}

theorem Lower.current (h : Lower x b t) : x b=clock t := by
  simpa using h 0

theorem Lower.phase (h : Lower x b t) (e : t%13=u%13) : Lower x b u := by
  intro i
  rw [h,ground,ground,field,field,e]

theorem Lower.west (h : Lower x b t) : Lower x (b-41) (t+1) := by
  intro i
  rw [show b-41-↑i=b-↑(i+41:Nat) by omega,h,ground,skew]
  rfl

theorem Lower.behind (h : Lower x b t) : ¬hit x (b-41) := by
  rintro ⟨p,q⟩
  have a : ∀ j : Fin 13, ground j.val 41=false → ground j.val 40=false := by decide +kernel
  have e := a ⟨t%13,by omega⟩
  simp only [ground,field,Nat.mod_mod] at e
  rw [show b-41=b-↑(41:Nat) by omega,h] at p
  rw [show b-41+1=b-↑(40:Nat) by omega,h] at q
  exact Bool.false_ne_true ((e p).symm.trans q)

theorem Lower.far (h : Lower x b t) (j : Nat) : ¬hit x (b-41*↑(j+1:Nat)) := by
  induction j generalizing b t with
  | zero => simpa using h.behind
  | succ j ih =>
    rw [show b-41*↑(j+1+1:Nat)=b-41-41*↑(j+1:Nat) by omega]
    exact ih h.west

theorem Lower.next (h : Lower x b t) (d : ¬hit x b) : Lower (step x) b (t+1) := by
  intro i
  rw [step,show b-↑i-1=b-↑(i+1:Nat) by omega,h,h]
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,center]
    change localRule _ (clock t) (x (b+1))=clock (t+1)
    rw [hit,h.current] at d
    cases m : clock t with
    | false =>
      have e : x (b+1)=false := Bool.eq_false_iff.mpr fun k => d ⟨m,k⟩
      rw [e,cancel]
    | true => simp [localRule]
  | succ i =>
    rw [show b-↑(i+1:Nat)+1=b-↑i by omega,h]
    rw [ground,back t (i+1)]
    exact cancel (ground (t+1) (i+1)) (ground t (i+1)) (ground t i)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
