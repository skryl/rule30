import Rule30.Quad.GliderPulseRead

/-! The three cards immediately preceding the final probe.
Each cone includes 22 bits of the next, still waiting, record. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler Plan.Packed
open Tally (entry rest Stream Card Machine duration phase tile value)

structure Stage (x : Row) (t : Nat) (j : Int) (q : Bool) (s : Stream) (c : Card) : Prop where
  ready : Machine (frame x t) j q s
  item : s 0=c

def wing (c : Card) (q : Bool) (d a : Nat) :=
  join 1 22 (tile c (phase q+d) >>> 2502) a

variable {x : Row} {s : Stream} {j : Int} {q : Bool} {c : Card}
  {t d e n m p a b u : Nat}

theorem Stage.pass (h : Stage x t j q s c) :
    Tally.Done (frame x t) (j-2524) (duration c q) (value c) (rest s 1) := by
  have f := h.ready.step
  rwa [h.item] at f

theorem Stage.continue (h : Stage x t j q s c) :
    Machine (frame x (t+duration c q)) (j-2524) (value c) (rest s 1) := by
  rw [add]
  exact h.pass.ready

theorem Stage.launch (h : Stage x t j q s c) :
    Has (frame x t) (j-2524) (entry c q).len (entry c q).raw := by
  have z := h.ready.bank.first
  rw [h.item] at z
  have w : Tally.Mark (frame x t) (j-2524+2524) q := by
    rw [Int.sub_add_cancel]
    exact h.ready.mark
  exact Has.append z w

theorem Stage.fresh (h : Stage x t j q s c) (e : d≤duration c q) :
    Tally.Bank (frame x (t+d)) (j-2524) (phase q+d) (rest s 1) := by
  rw [add]
  exact h.ready.bank.tail.wait (Tally.phase_zero q) (fun i g => h.pass.quiet i (by omega))

theorem Stage.extend (h : Stage x t j q s c) (g : d≤duration c q)
    (z : Has (frame x (t+d)) (j-2524) n a) :
    Has (frame x (t+d)) (j-2546) (22+n) (wing (s 1) q d a) := by
  have b := h.fresh g 0
  rw [rest,Nat.add_zero] at b
  have w : Has (frame x (t+d)) (j-2546) 22 (tile (s 1) (phase q+d) >>> 2502) := by
    intro i hi
    rw [Nat.testBit_shiftRight,b _ (by omega)]
    congr 1
    unfold Tally.slot;omega
  exact w.append (by rw [show j-2546+↑(22:Nat)=j-2524 by omega];exact z)

theorem Stage.low (h : Stage x t j q s c) (l : t≤u) (r : u<t+duration c q)
    (far : -1757-↑u+11<j-2524) : ¬signal x u := by
  have z := h.fresh (d:=u-t) (by omega)
  rw [Nat.add_sub_of_le l] at z
  exact waiting z far

theorem Stage.quiet (h : Stage x t j q s c)
    (loc : j-2524+↑p+↑t= -1757)
    (test : rejects (22+(entry c q).len) (wing (s 1) q 0 (entry c q).raw)
      (p+22) (p+12)=true) :
    between x t (t+duration c q) := by
  intro u l r
  by_cases far : -1757-↑u+11<j-2524
  · exact h.low l r far
  exact cone (h.extend (Nat.zero_le _) h.launch) (by omega) test (by omega) (by omega)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

private theorem idleCheck (a b : Bool) :
    rejects (22+(entry Threshold.idle false).len)
      (wing (.probe a b) false 0 (entry Threshold.idle false).raw) (253+22) (253+12)=true := by
  cases a <;> cases b <;> decide +kernel

private theorem probeCheck (a b : Bool) :
    rejects (22+(entry (.probe a b) false).len)
      (wing .gain false 0 (entry (.probe a b) false).raw) (845+22) (845+12)=true := by
  cases a <;> cases b <;> decide +kernel

theorem idleQuiet {a b : Bool} (h : Stage x t j false s Threshold.idle)
    (z : s 1=.probe a b) (loc : j+↑t=514) : between x t (t+1932) :=
  h.quiet (p:=253) (by omega) (by rw [z];exact idleCheck a b)

theorem probeQuiet {a b : Bool} (h : Stage x t j false s (.probe a b))
    (z : s 1=.gain) (loc : j+↑t= -78) : between x t (t+duration (.probe a b) false) :=
  h.quiet (p:=845) (by omega) (by rw [z];exact probeCheck a b)

def gainPos (q : Bool) := if q then 1414 else 1437
def gainTick (q : Bool) := if q then 585 else 574
def gainSize (q : Bool) := if q then 1792 else 1801

private theorem gainTest (q : Bool) :
    rejects (22+(entry .gain q).len) (wing probe q 0 (entry .gain q).raw)
      (gainPos q+22) (gainTick q)=true ∧
    rejects (22+gainSize q) (wing probe q (gainTick q)
      (gainAt q (gainTick q) (gainSize q)).raw)
      (gainPos q+22-gainTick q) (gainPos q+12-gainTick q)=true := by
  cases q <;> decide +kernel

theorem gainQuiet (h : Stage x t j q s .gain) (z : s 1=probe)
    (loc : j-2524+↑(gainPos q)+↑t= -1757) : between x t (t+duration .gain q) := by
  intro u l r
  by_cases far : -1757-↑u+11<j-2524
  · exact h.low l r far
  by_cases small : u<t+gainTick q
  · have w := h.extend (Nat.zero_le _) h.launch
    rw [z] at w
    exact cone w (by omega) (gainTest q).1 l small
  have a : Table.Reach (entry .gain q) (gainAt q (gainTick q) (gainSize q)) := by
    cases q
    · exact gain0
    exact gain1
  have e : gainTick q≤duration .gain q ∧ gainTick q≤gainPos q := by cases q <;> decide
  have b := (a h.launch).2
  rw [←add,show (gainAt q (gainTick q) (gainSize q)).tick-(entry .gain q).tick=gainTick q by
    simp only [gainAt,entry];omega] at b
  have w := h.extend e.1 b
  rw [z] at w
  exact cone w (by omega) (gainTest q).2 (by omega) (by omega)

end Rule30.Quad.Glider.Pulse
