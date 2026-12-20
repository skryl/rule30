import Rule30.HiddenFollowPairProbe

/-!
A period-17 slot with a literal query and a literal data cell,
five sites apart. A zero query carries an outside pulse through
in exactly 612 ticks for either data value. A high query emits
a pulse 34 ticks later for data one than for data zero.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
open HiddenFollow.Pair (Pass Cycle)
open HiddenFollow
open HiddenTile
open Relay (evolve play seam)
open Ruler (frame)

def block (d : Bool) := 2^156*(2^390*Pair.pad+Pair.cell d false)+Pair.pad
def word (q d : Bool) :=
  (Pair.layer 702 (block false) 2 ||| (d.toNat <<< 337)) ||| (q.toNat <<< 342)
def delay (d : Bool) := 287+34*d.toNat
def tag (d : Bool) := if d then 132 else 52

def Quiet (x : Row) (j : Int) (t : Nat) :=
  ∀i<t, Strip (frame x i) j 2 (clock false (2+i)%4)
def Wave (x : Row) (j : Int) (t : Nat) :=
  Quiet x j t ∧ seam.On (frame x t) j ∧ (2+t)%17=0

set_option exponentiation.threshold 1200
set_option maxRecDepth 8192
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem idle (d : Bool) : Pass 702 (block d) 612 := by
  have e := Pair.ordinary false
  have y : Pass 156 Pair.pad 136 := e.both e (by decide +kernel)
  have c : ∀d,Cycle (390+156) (2^390*Pair.pad+Pair.cell d false) := by decide +kernel
  have u := (Pair.passive (a:=d) (b:=false) (by simp)).both y (c d)
  exact y.both u ((by decide +kernel : ∀d,Cycle (156+(390+156)) (block d)) d)

theorem dormant (d : Bool) : word false d=Pair.layer 702 (block d) 2 := by
  cases d <;> decide +kernel

theorem pins (q d : Bool) (n : Nat) :
    (word q d).testBit n=if n=337 then d else if n=342 then q else (word false false).testBit n := by
  by_cases u : n=337
  · subst n;cases q <;> cases d <;> decide +kernel
  by_cases u1 : n=342
  · subst n;cases q <;> cases d <;> decide +kernel
  have w (a : Bool) (r : Nat) (h : n≠r) : (a.toNat <<< r).testBit n=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases b : r≤n
    · rw [Bool.and_eq_false_iff]
      right
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show a.toNat<2^1 by cases a <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [decide_eq_false b,Bool.false_and]
  simp only [word,Nat.testBit_or,w d 337 u,w q 342 u1,w false 337 u,w false 342 u1,
    Bool.or_false,if_neg u,if_neg u1]

private def seen (d : Bool) : Nat → Bool
  | 0 => true
  | t+1 => decide (play (word true d) t%4=clock false (2+t)%4) && seen d t

private theorem checks (d : Bool) :
    seen d (delay d)=true ∧ tag d<seam.count ∧ seam.width (tag d)≤702-2*delay d ∧
    play (word true d) (delay d)%2^(seam.width (tag d))=seam.value (tag d) := by
  cases d <;> decide +kernel

private theorem earlier {d : Bool} {n i : Nat} (h : seen d n=true) (l : i<n) :
    play (word true d) i%4=clock false (2+i)%4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [seen,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases g : i=n
    · rw [g];exact h.1
    exact ih h.2 (by omega)

variable {x : Row} {j : Int} {d : Bool} {t : Nat}

theorem launch (h : Strip x j 702 (word true d)) : Wave x j (delay d) := by
  obtain ⟨a,b,c,f⟩ := checks d
  have r : delay d≤321 := by cases d <;> decide
  exact ⟨fun i l => (evolve h i).trim (by omega) (earlier a l),
    ⟨tag d,b,(evolve h (delay d)).trim c f⟩,by unfold delay;omega⟩

theorem step (s : Strip (frame x t) j 702 (Pair.layer 702 (block d) (2+t)))
    (q : Strip (frame x t) (j+702) 2 (clock false (2+t)%4)) :
    Strip (frame x (t+1)) j 702 (Pair.layer 702 (block d) (2+(t+1))) := by
  have z := Pace.join (j:=j+702) (l:=702)
    (by rwa [show j+702-↑(702:Nat)=j by omega]) q ((idle d).1.parts (2+t)).1
  rw [show j+702-↑(702:Nat)=j by omega] at z
  rw [←Nat.add_assoc,Pair.layer]
  exact z.next.trim (by decide) rfl

theorem still (s : Strip x j 702 (word false d)) (a : Quiet x (j+702) t) :
    Strip (frame x t) j 702 (Pair.layer 702 (block d) (2+t)) := by
  induction t with
  | zero => rwa [Ruler.origin,Nat.add_zero,←dormant]
  | succ t ih => exact step (ih (fun r l => a r (by omega))) (a t (by omega))

theorem relay (s : Strip x j 702 (word false d)) (h : Wave x (j+702) t) :
    Wave x j (t+612) := by
  have w := still s h.1
  have e := (idle d).1
  rw [e.reduce,h.2.2,Pair.layer] at w
  obtain ⟨l,b,_⟩ := (idle d).2 w h.2.1
  rw [←Ruler.add] at b
  have q := h.2.2
  refine ⟨?_,b,by omega⟩
  intro i z
  by_cases f : i<t
  · exact (still s (fun r a => h.1 r (by omega) : Quiet x (j+702) i)).trim
      (by decide) (e.parts (2+i)).2
  have y := l (i-t) (by omega)
  rwa [←Ruler.add,Nat.add_sub_of_le (by omega),clock,
    show (i-t)%17=(2+i)%17 by omega] at y

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
