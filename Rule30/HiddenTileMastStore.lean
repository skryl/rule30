import Rule30.HiddenTileMastTrace
import Rule30.CompassQueueFlareRetryRead

/-! Two tunings of the same receiver. With r=false the sole marked
opportunity is the generated head. With r=true the initial head
also has a marked opportunity. The visible receiver sites and both
periodic tails are identical for all eight combinations. -/
namespace Rule30.HiddenTile.Mast
open Rotor.Front.Pair.Compass.Queue.Flare.Retry (input fuel second)

def spacer (r a : Bool) : Nat :=
  if a then (if r then 0xc7b406029c7 else 0x17daa96029c7) else 0xe3bc06029c7

def seed (r a b : Bool) := spacer r a + 2^45 * fuel a b
def start (r a b : Bool) := row (seed r a b)

def install (r : Bool) := code (fun w => seed r (w.head?.getD false) (w[1]?.getD false))

def result (r a b : Bool) := (r && a) || b

def lock (r a b : Bool) : Nat :=
  if a then
    if r then (if b then 630 else 448)
    else (if b then 3920 else 700)
  else if b then 3724 else 364

variable (r a b : Bool)

theorem placed : (install r).row (input a b)=start r a b := encoded _ _

theorem low (i : Int) (l : i<24) : start r a b i=start false false false i := by
  rw [start,start,row,row]
  split
  · rfl
  have e : seed r a b%2^24=seed false false false%2^24 := by
    cases r <;> cases a <;> cases b <;> decide
  have v := congrArg (fun z : Nat => z.testBit i.toNat) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i.toNat<24),
    Bool.true_and] at v
  exact v

theorem oneBit :
    flip (start r a false) (45+↑(second a))=start r a true := by
  have e : seed r a true=seed r a false ^^^ 2^(45+second a) := by
    cases r <;> cases a <;> decide
  funext i
  rw [flip,start,start,row,row,e]
  by_cases g : i=45+↑(second a)
  · rw [if_pos g,if_neg (by omega),if_neg (by omega),Nat.testBit_xor,
      Nat.testBit_two_pow,decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg g]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem checkedEntry :
    ∀ r a b : Bool,pass (result r a b) 0 (seed r a b) (lock r a b)=true := by
  decide +kernel

theorem stored : Stored (result r a b) (start r a b) (lock r a b) :=
  (installed _).accept (checkedEntry r a b)

theorem fires (t : Nat) :
    detector.fires (run (start r a b) t) ↔ result r a b=true ∧
      ∃ k,t=lock r a b+9+14*k := (stored r a b).reports t

theorem eventually :
    detector.eventually (start r a b) ↔ result r a b=true :=
  (stored r a b).eventually

theorem memory (k : Nat) :
    run (start r a b) (lock r a b+14*k) 0=result r a b := by
  rw [run_add]
  exact (stored r a b).2.readback k

end Rule30.HiddenTile.Mast
