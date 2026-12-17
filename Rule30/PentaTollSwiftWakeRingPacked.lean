import Rule30.PentaTollSwiftWakeRingRun

/-!
A kernel-checked finite example on ordinary seeds A = 1, B = 0 or
1. Bit k of the packed initial row is site 1904 − k. At tick 722
a separate comparison may reverse exactly the cell at site −607.
All subsequent rows use the same Rule 30 update.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def row (b : Bool) := install 0 true b
def trial (b m : Bool) :=
  if m then invert (run (row b) 722) (-607) else run (row b) 722
def played (b m : Bool) (t : Nat) := run (trial b m) (t-722)

theorem ordinary (b : Bool) {t : Nat} (l : 722≤t) : played b false t=run (row b) t := by
  change run (run (row b) 722) (t-722)=_
  rw [←run_add,Nat.add_sub_of_le l]

theorem only (b : Bool) :
    played b true 722 (-607)=(!played b false 722 (-607)) ∧
    ∀ i,i≠ -607 → played b true 722 i=played b false 722 i := by
  simp [played,trial,invert,run]

def core : Nat := ((2^3840-1)/255)*193
def seed (b : Bool) := (core ||| 2^1877) ||| (if b then 2^1875 else 0)
def early (b : Bool) := evolve (seed b) 722
def shifted (b m : Bool) := early b ^^^ (if m then 2^1789 else 0)
def late (b m : Bool) (t : Nat) := evolve (shifted b m) (t-722)
def peek (b m : Bool) (t : Nat) (j : Int) := (late b m t).testBit (1904-j-↑t).toNat

theorem coreBit (i : Nat) (l : i<3840) :
    core.testBit i=ZeroReturn.GrowingGate.ether (1904-↑i) := by
  have low : ∀ k : Fin 8,core.testBit k.val=ZeroReturn.GrowingGate.ether (1904-↑k.val) := by
    decide +kernel
  have rep : core >>> 8 = core % 2^3832 := by decide +kernel
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases v : i<8
    · exact low ⟨i,v⟩
    have z := congrArg (fun n => Nat.testBit n (i-8)) rep
    dsimp only at z
    rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,show 8+(i-8)=i by omega,
      decide_eq_true (by omega),Bool.true_and,ih (i-8) (by omega) (by omega)] at z
    rw [z,ZeroReturn.GrowingGate.ether,ZeroReturn.GrowingGate.ether,
      show (1904-(↑(i-8:Nat):Int))%8=(1904-↑i)%8 by omega]

theorem seedBit (b : Bool) (i : Nat) (l : i<3840) :
    (seed b).testBit i=row b (1904-↑i) := by
  rw [seed,Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow,coreBit _ l,row,literal,
    show distance 0=24 by rfl]
  by_cases u : i=1877
  · subst i;cases b <;> decide +kernel
  by_cases v : i=1875
  · subst i;cases b <;> decide +kernel
  have d : (1904-↑i:Int)≠27 := by omega
  have e : (1904-↑i:Int)≠29 := by omega
  cases b
  · simp [d,e,u,Ne.symm u]
  rw [if_pos rfl,Nat.testBit_two_pow]
  simp [d,e,u,v,Ne.symm u,Ne.symm v]

theorem block (x : Row) (r t : Nat) (cap : Int) {i : Nat}
    (g : ∀ k,k≤i+2*t → r.testBit k=x (cap-↑k)) :
    (evolve r t).testBit i=run x t (cap-↑t-↑i) := by
  have h (k : Nat) (l : k≤i+2*t) : r.testBit k=move x (16-cap) (16-↑k) := by
    rw [g k l,move,show (16:Int)-↑k-(16-cap)=cap-↑k by omega]
  have p := packed _ _ _ _ h i (Nat.le_refl _)
  rwa [ray,shift,show (16:Int)-↑i-↑t-(16-cap)=cap-↑t-↑i by omega] at p

theorem shiftBit (b m : Bool) (i : Nat) (l : i<2396) :
    (shifted b m).testBit i=trial b m (1182-↑i) := by
  have z : (early b).testBit i=run (row b) 722 (1182-↑i) :=
    block (row b) (seed b) 722 1904 (fun k v => seedBit b k (by omega))
  rw [shifted,Nat.testBit_xor,z,trial]
  cases m
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow]
  by_cases a : i=1789
  · subst i;simp [Nat.testBit_two_pow,invert]
  have d : (1182-↑i:Int)≠ -607 := by omega
  simp [Nat.testBit_two_pow,a,Ne.symm a,invert,d]

theorem accurate (b m : Bool) (t : Nat) (j : Int) (l : 722≤t)
    (e : j+↑t≤1904) (w : ↑t-j<1936) : peek b m t j=played b m t j := by
  have z := block (trial b m) (shifted b m) (t-722) 1182 (i:=(1904-j-↑t).toNat)
    (fun k v => shiftBit b m k (by omega))
  rw [show (1182:Int)-↑(t-722:Nat)-↑(1904-j-↑t).toNat=j by omega] at z
  exact z

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
