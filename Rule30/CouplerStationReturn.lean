import Rule30.CouplerStationInput

/-! A pair of autonomous zero-tailed inputs. Both start with an undisturbed
forty-cell interval east of the station. A single bit at site +88 reaches
the common contact at +41 fourteen clock periods later. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Station

def startWord (v : Bool) : Nat := 0xb990e272fe45c9163e6e22f16 ^^^ (2^87*v.toNat)

def start (b : Int) (v : Bool) := lay b 11 (startWord v)

theorem single (b j : Int) :
    start b true j = if j=b+88 then true else start b false j := by
  by_cases h : j=b+88
  · rw [h,if_pos rfl,start,show b+88=b+1+↑(87:Nat) by omega,upper]
    decide
  rw [if_neg h,start,start,lay,lay]
  split
  · rfl
  rw [show startWord true=startWord false ^^^ 2^87 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp

theorem input (b : Int) (v : Bool) : start b v (b+88)=v := by
  rw [start,show b+88=b+1+↑(87:Nat) by omega,upper]
  cases v <;> decide

theorem undisturbed (b : Int) (v : Bool) (i : Nat) (e : i<40) :
    start b v (b+1+↑i)=ground 11 (532-i) := by
  have c : ∀ a : Bool, ∀ j : Fin 40,
      (startWord a).testBit j.val=ground 11 (532-j.val) := by decide +kernel
  rw [start,upper]
  exact c v ⟨i,e⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private def installed (v : Bool) (_ y : Nat) := (y%2^41)==pattern v

private theorem exactRun :
    ∀ v : Bool, inspect (installed v) 182 11 (startWord v)=true := by decide +kernel

theorem arrives (b : Int) (v : Bool) :
    trace (start b v) b 11 182 ∧ Ready (run (start b v) 182) b ∧
    run (start b v) 182 (b+41)=v := by
  obtain ⟨h,y,e,u⟩ := inspected (exactRun v) b
  rw [installed,beq_iff_eq] at e
  refine ⟨h,⟨h.2.phase (by decide),?_⟩,?_⟩
  · intro i hi
    have a : plate.testBit i=(pattern v).testBit i := by
      rw [pattern,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : plate<2^40),
        if_pos hi]
    rw [start,u,upper,a,←e,Nat.testBit_mod_two_pow,decide_eq_true (by omega)]
    simp
  rw [start,u,show b+41=b+1+↑(40:Nat) by omega,upper]
  have a : (pattern v).testBit 40=v := by cases v <;> decide
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true (by decide),Bool.true_and] at a
  exact a

theorem fires (b : Int) : First (start b false) b 286 := by
  obtain ⟨h,u,e⟩ := arrives b false
  have f := u.send e
  rw [show 286=182+104 by decide]
  refine ⟨?_,?_⟩
  · rw [run_add]
    exact f.1
  intro i hi
  by_cases a : i<182
  · exact (h.1 _ a).2
  rw [show i=182+(i-182) by omega,run_add]
  exact f.2 _ (by omega)

theorem quiet (b : Int) : Off (start b true) b := by
  obtain ⟨h,u,e⟩ := arrives b true
  exact h.off (u.block e).1

theorem veto (b : Int) (v : Bool) :
    First (edit (run (start b v) 182) b false) b 104 ∧
    Off (edit (run (start b v) 182) b true) b :=
  (arrives b v).2.1.diagnostic

end Station
end Rule30.Coupler
