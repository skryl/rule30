import Rule30.DoubleRelayBobbinTrackPulseDuetWalk

/-! The two rank readers use disjoint eastern cones through their
generated singleton. Both run on a single stationary Loop board. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
open Packet
set_option Elab.async false

def word (a b : Bool) := 66 + ((wire a) <<< 8) + ((wire b) <<< 180)
def data (a b : Bool) : Row := fun i => (word a b).testBit (i-1).toNat
def row (a b : Bool) := (Loop.plan false).board (data a b)

def Prepared (a b : Bool) (x : Row) :=
  (Loop.plan false).Installed x ∧ Has x 1 1342 (word a b)

theorem east (a b : Bool) (i : Nat) : row a b (1+i)=(word a b).testBit i := by
  by_cases u : 2≤i
  · rw [row,Plan.east _ _ _ (by omega),data,show ((1:Int)+↑i-1).toNat=i by omega]
  have l : i=0 ∨ i=1 := by omega
  rcases l with rfl|rfl <;> cases a <;> cases b <;> rfl

theorem ready (a b : Bool) : Prepared a b (row a b) :=
  ⟨Plan.loaded _ _,fun i _ => (east _ _ i).symm⟩

theorem literals (a b : Bool) : row a b 12=(!a) ∧ row a b 184=(!b) := by
  rw [show (12:Int)=1+↑(11:Nat) by decide,show (184:Int)=1+↑(183:Nat) by decide,east,east]
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem fixed (a b : Bool) (i : Int) (u : i≠12) (v : i≠184) :
    row a b i=row false false i := by
  by_cases l : i<3
  · simp [row,Plan.board,l]
  rw [show i=1+↑(i-1).toNat by omega,east,east,show word a b=
      word false false ^^^ (if a then 2^11 else 0) ^^^ (if b then 2^183 else 0)
      by cases a <;> cases b <;> decide]
  have s : (i-1).toNat≠11 := by omega
  have t : (i-1).toNat≠183 := by omega
  cases a <;> cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_two_pow,
      Ne.symm s,Ne.symm t,s,t] <;> simp

theorem blank (a b : Bool) (i : Int) (l : 188≤i) : row a b i=false := by
  rw [show i=1+↑(i-1).toNat by omega,east]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show word a b<2^187 by cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable {x : Row} {a b : Bool}

theorem sources (h : Prepared a b x) : loaded a x 9 ∧ loaded b x 181 := by
  constructor
  · intro i l
    rw [show (↑(9:Nat):Int)+i=1+↑(8+i) by omega,←h.2 _ (by omega)]
    exact (by decide +kernel : ∀u v : Bool,∀j : Fin 152,
      (wire u).testBit j.val=(word u v).testBit (8+j.val)) a b ⟨i,l⟩
  intro i l
  rw [show (↑(181:Nat):Int)+i=1+↑(180+i) by omega,←h.2 _ (by omega)]
  exact (by decide +kernel : ∀u v : Bool,∀j : Fin 152,
    (wire v).testBit j.val=(word u v).testBit (180+j.val)) a b ⟨i,l⟩

theorem heads (h : Prepared a b x) : run x 74 83=a ∧ run x 74 255=b :=
  ⟨generated (sources h).1,generated (sources h).2⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
