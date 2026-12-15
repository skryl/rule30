import Rule30.DoubleDetector
import Rule30.DoubleScheduleMask
import Rule30.DoubleGuard

/-!
Align the last nonzero pair of flags with the terminal row. The
program begins at least 80 ticks before the first flag. The upper 28 rays
follow the counter port, independently of the marker instructions.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass
open Four.Signed (alarm)
open Switch (Strip)

theorem report_word {x : Row} {q v : Nat} (h : Strip x 0 q)
    (m : Guard.Match q v) : Report x v := by
  have e : marked x=true ↔ q%512=167 := (marked.iff _).trans (alarm_word h)
  refine ⟨?_,(alarm_word h).trans m.2⟩
  rw [← m.1,signal,observe,flag_word h]
  by_cases a : marked x=true
  · rw [if_pos a,if_pos (e.mp a)]
  rw [if_neg a,if_neg (mt e.mpr a)]

/-- A finite moving controller. The upper 28 rays implement the same
phase and parity port in all layouts. Extra low rays are available for
higher digits. The phase compensates for the prefix length. -/
structure Panel where
  low : Nat
  extra : Nat
  phase : Nat
  short : extra+low<64
  early : 28+low≤phase
  word : Mask.Table → State → Nat
  high : ∀ m s, word m s >>> low = Mask.code m s
  lead : ∀ m s, word m s<2^(28+low)
  lap : ∀ m s, power (phase+80+extra) (word m s)=word m s
  steps : ∀ m s n, power (64*n) (word m s)=word m (iterateSource (Mask.step m) s n)
  clean : ∀ m s (r : Fin (28+low)), (power (phase-r.val) (word m s) >>> r.val)%512≠167

def narrow : Panel where
  low := 0
  extra := 0
  phase := 1968
  short := by decide
  early := by decide
  word := Mask.code
  high _ _ := by rw [Nat.shiftRight_zero]
  lead m s := (Mask.code_lead m s).2
  lap m s := by rw [power_sweep]; exact Mask.code_period m s
  steps m s n := by rw [power_sweep]; exact Mask.code_steps m s n
  clean m s r := by rw [power_sweep]; exact Mask.code_clean m s r

/-- A finite preparation method with an unchanged upper trajectory
and certified stationary observations throughout its duration. -/
structure Compiler where
  panel : Panel
  padding : Nat
  build : Nat → Nat → (Nat → Fin 4) → Nat
  top : ∀ x n tag, build x n tag >>> (80+64*n+64*padding+panel.extra) = power (80+64*n+64*padding+panel.extra) x
  read : ∀ x n tag {d q : Nat}, d<80+64*n+64*padding+panel.extra → power d q=build x n tag >>> d →
    Guard.Match q (scheduled n tag d)

def guarded : Compiler := ⟨narrow,0,program,program_top,program_read⟩

namespace Mask
variable (m : Table) (s : State)

def span := (last m s-first m s).toNat
def tags (j : Nat) : Fin 4 :=
  ⟨(atTime m s (last m s-j)).tag,State.tag_lt_four _⟩

theorem span_eq : (span m s:Int)=last m s-first m s := by
  unfold span
  have := first_le_last m s
  omega

def value (z : Int) :=
  if z%64=0 then (atTime m s (z/64)).tag else 0

theorem value_launch (i : Int) : value m s (64*i)=(atTime m s i).tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

theorem value_bounds {m : Table} {s : State} {z : Int} (h : value m s z≠0) :
    64*first m s≤z ∧ z≤64*last m s := by
  unfold value at h
  split at h
  · have := bounds h
    omega
  contradiction

theorem value_back (d : Nat) :
    value m s (64*last m s-↑d)=scheduled (span m s) (tags m s) d := by
  have a := span_eq m s
  rw [scheduled]
  split
  · rename_i h
    rw [show 64*last m s-(d:Int)=64*(last m s-↑(d/64:Nat)) by omega,value_launch]
    rfl
  rename_i h
  by_cases e : value m s (64*last m s-↑d)=0
  · exact e
  have := value_bounds e
  unfold value at e
  split at e <;> omega

end Mask

namespace Compiler
open Mask
variable (c : Compiler) (m : Table) (s : State)

def gap := 80+64*span m s+64*c.padding+c.panel.extra
def origin := first m s-c.padding

/-- Move back from the first padded command to the beginning of the prefix. -/
def start := power c.panel.phase (c.panel.word m (atTime m s (c.origin m s)))

theorem start_top : power (c.gap m s) (c.start m s)=c.panel.word m (atTime m s (last m s)) := by
  rw [gap,start,← power_plus,
    show c.panel.phase+(80+64*span m s+64*c.padding+c.panel.extra)=
      c.panel.phase+80+c.panel.extra+64*(span m s+c.padding) by omega,
    power_plus,c.panel.lap,c.panel.steps,← atTime_nat,atTime_add,
    show c.origin m s+↑(span m s+c.padding)=last m s by
      have := span_eq m s;unfold origin;omega]

def terminal := c.build (c.start m s) (span m s) (tags m s)

theorem terminal_atTime (t : Int) : c.terminal m (atTime m s t)=c.terminal m s := by
  have a : tags m (atTime m s t)=tags m s := by
    funext j
    apply Fin.ext
    simp only [tags,last_atTime,atTime_add,show t+(last m s-t-↑j)=last m s-j by omega]
  rw [terminal,terminal,a,span,span,start,start,origin,origin,first_atTime,last_atTime,atTime_add,
    show t+(first m s-t-↑c.padding)=first m s-↑c.padding by omega,
    show last m s-t-(first m s-t)=last m s-first m s by omega]

theorem terminal_top :
    c.terminal m s >>> c.gap m s=c.panel.word m (atTime m s (last m s)) :=
  (c.top _ _ _).trans (c.start_top m s)

theorem terminal_strip :
    Strip (seed (c.terminal m s)) (c.gap m s) (c.panel.word m (atTime m s (last m s))) := by
  rw [← c.terminal_top]
  exact seed.shift _ _

/-- Before the program, only the translated port remains. -/
theorem early {q r : Nat} (e : power (c.gap m s+r) q=c.terminal m s >>> (c.gap m s+r)) :
    q=if r<28+c.panel.low then power (c.panel.phase-r) (c.panel.word m (atTime m s (c.origin m s))) >>> r else 0 := by
  rw [Nat.shiftRight_add,c.terminal_top] at e
  split
  · apply power_inj (n:=c.gap m s+r)
    rw [e,← power_shift,← power_plus,show c.panel.phase-r+(c.gap m s+r)=c.panel.phase+c.gap m s by
      have := c.panel.early; omega,
      power_plus]
    exact congrArg (fun x => x >>> r) (c.start_top m s).symm
  have w : c.panel.word m (atTime m s (last m s)) >>> r=0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (c.panel.lead _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have zero (n : Nat) : power n 0=0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [w,← zero (c.gap m s+r)] at e
  exact power_inj e

theorem past (d : Nat) :
    Report (world (c.terminal m s) (-↑d)) (value m s (64*last m s-↑d)) := by
  obtain ⟨q,h⟩ := world.strip (c.terminal m s) (-↑d) 0
  have e := world.back h
  by_cases l : d<c.gap m s
  · rw [value_back]
    exact report_word h (c.read (c.start m s) (span m s) (tags m s) l e)
  have a : value m s (64*last m s-↑d)=0 := by
    by_cases f : value m s (64*last m s-↑d)=0
    · exact f
    have := value_bounds f
    have := span_eq m s
    unfold gap at l
    omega
  rw [a]
  apply Report.absent
  rw [alarm_word h]
  obtain ⟨r,rfl⟩ : ∃ r, d=c.gap m s+r := ⟨d-c.gap m s,by omega⟩
  rw [c.early m s e]
  split
  · rename_i hr
    exact c.panel.clean m _ ⟨r,hr⟩
  decide

theorem terminal_marked : alarm.fires (seed (c.terminal m s)) := by
  have a := c.past m s 0
  rw [Int.natCast_zero,Int.neg_zero,Int.sub_zero,world.zero,value_launch] at a
  exact a.2.mpr (last_active m s)

/-- Every signed tick, including all gaps and the infinite future. -/
theorem track (z : Int) :
    Report (world (c.terminal m s) (z-64*last m s)) (value m s z) := by
  by_cases l : z≤64*last m s
  · have a := c.past m s (64*last m s-z).toNat
    rwa [show -↑(64*last m s-z).toNat=z-64*last m s by omega,
      show 64*last m s-↑(64*last m s-z).toNat=z by omega] at a
  have e : value m s z=0 := by
    by_cases a : value m s z=0
    · exact a
    have := value_bounds a
    omega
  rw [e,show z-64*last m s=↑(z-64*last m s).toNat by omega,world.pos]
  exact Report.absent (seed.silent (c.terminal_marked m s) (by omega))

end Compiler
end Rule30.Double
