import Rule30.CopperGuardLockGate

/-!
The same diagnostic flip which changes the observer verdict
destroys every later intended command. No alternative tape parses
at the intended rank and date. This is a comparison with the
unedited schedule, not a statement about arbitrary later dates.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

open Queue.Binary (bits digit)

theorem sameRank {c : Clock} {r k n m : Nat} {v : Word}
    (e : c.E+n=age k v) (h : r≤k) (z : Word)
    {x : Row} (g : x (c.tap r)≠c.row n (c.tap r)) :
    ¬parse c m x k z=true := by
  intro a
  let b := bits c m k z
  have u : r+1≤b := by unfold b bits;omega
  let q := c.offset (age k z) b
  have l : c.tap r≤c.d := by unfold Clock.tap;omega
  have y : (c.E+n)%2^(r+1)=age k z%2^(r+1) := by
    rw [e]
    rcases Nat.lt_or_eq_of_le h with t|rfl
    · have d (w : Word) : 2^(r+1)∣age k w :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 t) (Queue.Binary.aligned ..)
      rw [Nat.mod_eq_zero_of_dvd (d _),Nat.mod_eq_zero_of_dvd (d _)]
    rw [digit,digit]
  have d : (c.E+q)%2^(r+1)=age k z%2^(r+1) := by
    obtain ⟨f,j⟩ := Nat.pow_dvd_pow 2 u
    rw [show q=c.offset (age k z) b from rfl,c.offset_age,j,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have t := (c.band ..).mp ((c.test ..).mpr y) _ (c.decrease r) l
  have f := (c.band ..).mp ((c.test ..).mpr d) _ (c.decrease r) l
  exact g (((c.band ..).mp a _ (c.decreasing u) l).trans (f.trans t.symm))

variable {p : Program} {w : Word} {i : Int} {s j k : Nat}

def atCommand (p : Program) (w : Word) (i : Int) (j k : Nat) (F : Film) : Row :=
  fun a => F (startup p j+tick p w k) (place p w i (tick p w k) a)

theorem runAt (p : Program) (w : Word) (i : Int) (j k : Nat) :
    atCommand p w i j k (actual (initial p w i j))=
      (current p w).row (elapsed p w k) := by
  rw [←GuardChime.actual _ _ 0,←GuardPier.observed _ _ i]
  funext a
  rw [atCommand,actual,run_add,GuardLock.aligned]
  rfl

theorem loss (i : Int) (l : s<tick p w (j+1)) (h : j<k) (u : live p w k) (v : Word) :
    ¬parse (current p w) (raw p).length (atCommand p w i j k (alternate p w i j s)) k v=true := by
  have e : (current p w).E=age 0 w := rfl
  apply sameRank (Queue.Binary.reaches e u).2.1 (show j+1≤k by omega)
  rw [←runAt p w i j,current,Queue.Flare.Focus.location]
  have b : s≤tick p w k := by
    rcases Nat.lt_or_eq_of_le (show j+1≤k by omega) with g|g
    · have y := strictly p w u g;omega
    rw [←g];omega
  obtain ⟨t,r⟩ := Nat.exists_eq_add_of_le b
  have a := (Ruler.front (change (initial p w i j) (startup p j+s)
    (opportunity p w i j s)) t).1
  rw [atCommand,atCommand,r,←Nat.add_assoc,alternate,later,actual,
    run_add _ (startup p j+s),show place p w i (s+t) ((master p).tap (j+1))=
      opportunity p w i j s+↑t by unfold opportunity place GuardPrompt.ray;omega]
  exact a

end Rule30.Copper.GuardLock
