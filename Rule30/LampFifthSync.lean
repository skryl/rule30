import Rule30.LampFifthRun

/-!
Compare the detector streams at all intervening ticks, including
the case of an earlier low alarm. The comparison follows the real
trajectory to the selected tick and restarts from one altered site.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Candidate restore)
open LampLoop (alter)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- This diagnostic choice reads one register copy at tick zero.
When the copy is low it also reads four sites then. When high, it
reads four sites at tick two. Both choices precede the substitution. -/
def choose (u : Row) :=
  if u 1 then date (run u 2) else recovery (u 4) (u 5) (u 6) (u 8)

/-- Comparison with a single substitution at tick t, included
in the sampled row at that tick. -/
def trial (u : Row) (t d : Nat) : Row :=
  if d<t then run u d else run (copy u 5 t) (d-t)

theorem choices (u : Row) :
    (u 1=true ∧ (choose u=3 ∨ choose u=4 ∨ choose u=5 ∨ choose u=7)) ∨
    (u 1=false ∧ (choose u=1 ∨ choose u=3 ∨ choose u=4 ∨ choose u=7)) := by
  cases e : u 1
  · right
    refine ⟨rfl,?_⟩
    simp [choose,e,recovery]
    repeat' first | split | decide
  left
  refine ⟨rfl,?_⟩
  rw [choose,e]
  exact dates _

theorem range (u : Row) : 1≤choose u ∧ choose u≤7 := by
  rcases choices u with ⟨_,h⟩|⟨_,h⟩ <;> omega

variable {x y z t d : Nat}

theorem chosen (h : Ready x) : choose (row x)=schedule x := by
  rw [choose,physical h];rfl

/-- Two complete ready states with the same current and next register. -/
structure Together (x y : Nat) : Prop where
  real : Ready x
  altered : Ready y
  same : enable x=enable y
  high : enable (Quick.next x)=true
  other : enable (Quick.next y)=true

theorem Together.gate (p : Together x y) (b : Bool) (l : d<15) :
    (Quick.gate b).fires (run (row x) d) ↔ (Quick.gate b).fires (run (row y) d) := by
  have a := p.real.gates b (d/8) (d%8) (by omega)
  have c := p.altered.gates b (d/8) (d%8) (by omega)
  rw [show 8*(d/8)+d%8=d by omega] at a c
  rw [a,c]
  refine and_congr_right fun h => ?_
  rw [show d/8=0 by omega]
  change enable (Quick.next x)=b ↔ enable (Quick.next y)=b
  rw [p.high,p.other]

theorem Together.clock (p : Together x y) (l : d<17) :
    Pace.clocked.fires (run (row x) d) ↔ Pace.clocked.fires (run (row y) d) := by
  rw [Pace.timing p.real,Pace.timing p.altered]
  refine and_congr_right fun h => ?_
  have : d/8=0 ∨ d/8=1 := by omega
  rcases this with a|a <;> rw [a]
  · rw [word,word,p.same]
  change enable (Quick.next x)=true ↔ enable (Quick.next y)=true
  rw [p.high,p.other]

theorem Together.writes (p : Together x y) (i : Int) (l : i=1 ∨ i=2) :
    row x i=row y i ∧ run (row x) 8 i=run (row y) 8 i := by
  rw [p.real.pass,p.altered.pass]
  rcases l with rfl|rfl
  · exact ⟨p.same,p.high.trans p.other.symm⟩
  exact ⟨p.real.1.trans (p.same.trans p.altered.1.symm),
    p.real.next.1.trans (p.high.trans (p.other.symm.trans p.altered.next.1.symm))⟩

/-- The two branches agree on all western sites before the end
of the first round. -/
theorem west (p : Ready x) (a : t≤7) (b : d≤7) (i : Int) (c : i≤0) :
    trial (row x) t d i=run (row x) d i := by
  rw [trial]
  split
  · rfl
  next k =>
    rw [copy,p.partial t (by omega),show (5:Int)=1+↑(4:Nat) by decide,altered,
      advance _ _ _ (by omega),p.partial d (by omega),show t+(d-t)=d by omega,
      left _ _ c,left _ _ c]

theorem clockBefore (p : Ready x) (a : t≤7) (b : d<8) (l : 1≤t) :
    Pace.clocked.fires (run (row x) d) ↔ Pace.clocked.fires (trial (row x) t d) := by
  have z : Pace.Sync (run (row x) d) ↔ d=1 := by
    rw [p.partial d (by omega)]
    exact (show ∀ i : Fin 8, Pace.Sync (state i.val 0) ↔ i.val=1 by
      unfold Pace.Sync;decide +kernel) ⟨d,b⟩
  have e : Pace.Sync (trial (row x) t d) ↔ Pace.Sync (run (row x) d) := by
    unfold Pace.Sync
    rw [west p a (by omega) _ (by decide),west p a (by omega) _ (by decide),
      west p a (by omega) _ (by decide),west p a (by omega) _ (by decide),
      west p a (by omega) _ (by decide),west p a (by omega) _ (by decide),
      west p a (by omega) _ (by decide)]
  rw [Pace.fires,Pace.fires,e,z]
  refine and_congr_right fun q => ?_
  rw [q,trial]
  split
  · rfl
  rw [show t=1 by omega]
  rfl

/-- The packed check has restored the initial register value at
the first boundary. This suffices for agreement at the first gate. -/
theorem gateBefore (p : Ready x) (a : t≤7) (b : d<8)
    (m : (before x 4 t).testBit 0=false) (q : enable (after x 4 t)=enable (Quick.next x))
    (v : Bool) : (gate v).fires (run (row x) d) ↔ (gate v).fires (trial (row x) t d) := by
  by_cases c : d=7
  · subst d
    have e : trial (row x) t 7=state 7 (before x 4 t) := by
      rw [trial,if_neg (by omega)];exact atSeven p 4 a
    have s : (before x 4 t).testBit 1=enable (Quick.next x) := by
      rw [enable,after,Watched.tick_zero,localRule,m] at q
      simpa using q
    have w : (gate v).fires (run (row x) 7) ↔ enable (Quick.next x)=v := by
      simpa only [Nat.mul_zero,Nat.zero_add,true_and,word] using p.gates v 0 7 (by decide)
    rw [w,e,gate_iff,center,edge,show (2:Int)=1+↑(1:Nat) by decide,right,m,s]
    simp [clock]
  have s : run (row x) d 0=true := by
    rw [p.partial d (by omega),center,clock,decide_eq_true (by omega)]
  rw [gate_iff,gate_iff,west p a (by omega) 0 (by decide),s]
  simp

theorem afterRow (p : Ready x) (a : t≤7) (b : 8≤d)
    (m : (before x 4 t).testBit 0=false) :
    trial (row x) t d=run (row (after x 4 t)) (d-8) := by
  have e : run (copy (row x) 5 t) (8-t)=row (after x 4 t) := pass p 4 a m
  rw [trial,if_neg (by omega),show d-t=8-t+(d-8) by omega,run_add,e]

theorem realRow (p : Ready x) (b : 8≤d) :
    run (row x) d=run (row (Quick.next x)) (d-8) := by
  rw [←p.pass,←run_add,show 8+(d-8)=d by omega]

end Rule30.Quick.LampFifth
