import Rule30.CopperGuardHarborCertificate
import Rule30.CompassFourTerminal
/-! The eastern cells are an installed 512-tick reversible
controller, including on the runs where the fixed sensor never
reports. The whole program is restored after every return. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Trial

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Ruler (frame)

variable {v : State} {i : Int} {d b c : Bool}


def Mounted (x : Row) (i : Int) (v : State) :=
  Ready (fun j => x (i+j)) key v

theorem shifted (x : Row) (i : Int) (t : Nat) (j : Int) :
    run (fun k => x (i+k)) t j=run x t (i+j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show i+(j-1)=i+j-1 by omega,show i+(j+1)=i+j+1 by omega]

theorem Mounted.forever (h : Mounted x i v) (k : Nat) :
    Mounted (run x (512*k)) (i+↑(512*k:Nat)) (orbit key v k) := by
  have q := Ready.forever h k
  intro j
  have m := q j
  rw [frame,shifted,show i+(↑j+↑(512*k:Nat))=i+↑(512*k:Nat)+↑j by omega] at m
  exact m

theorem Mounted.readout (h : Mounted x i v) :
    x (i+5)=v.d ∧ x (i+4)=v.b ∧ x (i+1)=v.a ∧ x i=v.c :=
  ⟨h 5,h 4,h 1,by simpa using h 0⟩

def init (d : Bool) : State := ⟨d,true,true,true⟩
def arrived : State := ⟨true,false,false,false⟩

private theorem correct (d : Bool) (j : Nat) :
    (program d).testBit j=layout key (init d) j := by
  by_cases l : j<6
  · exact (show ∀d : Bool,∀j : Fin 6,
      (program d).testBit j.val=layout key (init d) j.val by decide +kernel) d ⟨j,l⟩
  have e := Signed.ready j
  rw [Signed.base,Int.add_comm,row,Quick.Decade.east] at e
  have m : program d=Signed.literal ^^^ (if d then (16:Nat) else 48) := by
    cases d <;> decide +kernel
  have u : (if d then (16:Nat) else 48)<2^6 := by cases d <;> decide
  have n := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (show 6≤j by omega)))
  rw [m,Nat.testBit_xor,n,Bool.xor_false,e,show j=j-6+6 by omega]
  rfl

theorem loaded (d : Bool) : Mounted (start d) 39 (init d) := by
  intro j
  change start d (39+↑j)=_
  have m : (0x24235fb173:Nat).testBit (38+j)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x24235fb173<2^38 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [start,row,show (39:Int)+↑j=1+↑(38+j:Nat) by omega,Quick.Decade.east,
    seed,Nat.testBit_or,m,Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show 38+j-38=j by omega,correct]

theorem raw (i : Int) :
    start d i=if i=44 then d else start false i := by
  by_cases l : i≤0
  · rw [if_neg (by omega)]
    simp only [start,row,packed,if_pos l]
  by_cases h : i<39
  · rw [if_neg (by omega)]
    simp only [start,row,packed,if_neg l,seed,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬38≤(i-1).toNat by omega),Bool.false_and]
  have f (u : Bool) : start u i=layout key (init u) (i-39).toNat := by
    simpa only [show 39+↑(i-39).toNat=i by omega] using loaded u (i-39).toNat
  rw [f,f]
  by_cases z : i<45
  · have k : i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 := by omega
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [if_neg (by omega),show (i-39).toNat=(i-39).toNat-6+6 by omega]
  rfl

theorem fifth : Mounted (run (start false) 2560) 2599 arrived := by
  have u := (loaded false).forever 5
  rw [show orbit key (init false) 5=arrived by decide +kernel] at u
  exact u

theorem synchronized : run (start false) 2560=row received :=
  Quick.Decade.full (valid longRun.1) 256


end Trial

end Rule30.Copper.GuardHarbor
