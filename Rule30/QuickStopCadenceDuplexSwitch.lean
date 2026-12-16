import Rule30.QuickStopCadenceDuplexSignal

/-! On either singleton, changing one cell replaces the whole moving half-line by that of the opposite branch. Every later contact of the edited copy remains valid. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare (Copy.flip)
open Watched.Control.Motion.Vault.Ray (walk)

def tick (b : Bool) := if b then 44 else 22
def rail (b : Bool) : Int := 53+↑(tick b)
def sampleAt (b : Bool) := run (board (!b) b) (tick b)
def edited (b : Bool) := Copy.flip (sampleAt b) (rail b)
def digit (b : Bool) : Nat := if b then 0x511 else 0x510

theorem atHead (b : Bool) : Top (sampleAt b) (rail b) (digit b) := by
  have v := shifted (upper (!b) b) (tick b)
  rw [show walk (label (!b) b) (tick b)=digit b by cases b <;> decide +kernel] at v
  exact v

theorem single (b : Bool) (i : Int) :
    edited b i≠sampleAt b i ↔ i=rail b := by
  by_cases h : i=rail b
  · subst i;simp [edited,Copy.flip]
  simp [edited,Copy.flip,h,Ne.symm h]

theorem changed (b : Bool) : Top (edited b) (rail b) (digit (!b)) := by
  intro i
  have v : digit (!b)=digit b ^^^ 1 := by cases b <;> decide
  rw [edited,Copy.flip,atHead b i,v,Nat.testBit_xor]
  cases i with
  | zero => simp
  | succ j =>
    rw [if_neg (by omega),Nat.testBit_lt_two_pow (by have := Nat.lt_two_pow_self (n:=j+1);omega : 1<2^(j+1)),
      Bool.xor_false]

theorem transfer (b : Bool) (t i : Nat) :
    run (edited b) t (rail b+↑t+↑i)=
    run (sampleAt (!b)) t (rail (!b)+↑t+↑i) := by
  rw [shifted (changed b) t i,shifted (atHead (!b)) t i]

theorem continued (b : Bool) : Rel (edited b) (rail b) (singleton (!b)) := by
  refine ⟨if b then 8 else 5,?_,?_⟩
  · have v : tag (if b then 8 else 5)=digit (!b) := by cases b <;> decide
    rw [v];exact changed b
  apply eq_cfg
  cases b <;> decide +kernel

theorem on_edited (b : Bool) (n : Nat) (u : before (singleton (!b)) n) :
    decode (contact (edited b) (rail b) (date (edited b) (rail b) n))=
      iterateSource CTS.next (singleton (!b)) n :=
  (continued b).recover u

theorem drains :
    date (edited true) (rail true) 1=33 ∧ CTS.halted (CTS.next (singleton false)) := by
  rw [date,date,contact,run,Int.natCast_zero,Int.add_zero,
    show read (edited true) (rail true)=packed (digit (!true)) from read_top (changed true)]
  exact ⟨by decide,rfl⟩

theorem productive (n : Nat) : ¬CTS.halted (iterateSource CTS.next (singleton true) n) :=
  never 2 n

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
