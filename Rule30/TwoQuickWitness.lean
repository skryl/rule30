import Rule30.TwoQuickFour

/-!
The nonhalting input (0,1) supplies the lower bound witness. Pack
the final two commands and three blank slots, then reduce arbitrary
lags using the period of the blank stream.
-/
namespace Rule30.Two.Quick.Sparse
open Rule30.Quick.Islands
open Rule30.Quick.Islands.Signal

def site (b : Bool) : Int := if b then 2 else 1
def wire (p : TapePair) (b : Bool) := if b then p.2 else p.1
def idleBits := slot false false false
def evidence :=
  stack 240 (slot true false false)
    (stack 240 (slot false true true)
      (stack 240 idleBits (stack 240 idleBits idleBits)))
def sample (b : Bool) := wire evidence b

theorem witness : sees (run (board 0 1) 1440) 1200 evidence := by
  have part (k : Nat) (a b v : Bool) (q : lane (script 0 1) k=⟨a,b⟩)
      (s : reg (lane (script 0 1)) false k=v) :
      sees (run (board 0 1) (240*k)) 240 (slot a b v) := by
    have t := full (at_slot (installed 0 1) k)
    rw [s,q] at t
    exact t
  have a := part 6 true false false (by decide +kernel) (by decide +kernel)
  have b := part 7 false true true (by decide +kernel) (by decide +kernel)
  have c := part 8 false false false (by decide +kernel) (by decide +kernel)
  have d := part 9 false false false (by decide +kernel) (by decide +kernel)
  have e := part 10 false false false (by decide +kernel) (by decide +kernel)
  rw [show 240*10=240*9+240 by rfl,run_add] at e
  have f := d.add e
  rw [show 240*9=240*8+240 by rfl,run_add] at f
  have g := c.add f
  rw [show 240*8=240*7+240 by rfl,run_add] at g
  have m := b.add g
  rw [show 240*7=240*6+240 by rfl,run_add] at m
  exact a.add m

theorem sampled (b : Bool) (i : Nat) (l : i<1200) :
    run (board 0 1) (1440+i) (site b)=(sample b).testBit i := by
  rw [run_add]
  cases b
  · exact (witness _ l).1
  exact (witness _ l).2

theorem idle_sample (b : Bool) (i : Nat) (l : 1920≤i) :
    run (board 0 1) i (site b)=(wire idleBits b).testBit (i%240) := by
  have h := normal (installed 0 1) (i/240) (i%240) (by omega)
  rw [Nat.div_add_mod,ended _ (by rw [size];omega : (script 0 1).length≤i/240)] at h
  cases b
  · exact h.1
  exact h.2

def lag (d : Nat) := if d<480 then d else 480+d%240

theorem lag_lt (d : Nat) : lag d<720 := by unfold lag;split <;> omega

theorem delayed (b : Bool) (i d : Nat) (l : i<480) :
    run (board 0 1) (1440+i+d) (site b)=(sample b).testBit (i+lag d) := by
  have j := lag_lt d
  rw [←sampled b _ (by omega)]
  unfold lag
  split
  · rw [Nat.add_assoc]
  rw [idle_sample _ _ (by omega),idle_sample _ _ (by omega)]
  congr 1
  omega

end Rule30.Two.Quick.Sparse
