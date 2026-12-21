import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! A fixed local word recognizes actual exhaustion on the moving register.
There is no sampling schedule. The proof excludes all earlier idle phases
and even an arbitrary six-tick approach to the required startup state. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Sentry
def symbol := 1209
def firing (x : Row) (n : Nat) := Data x n symbol
structure First (x : Row) (n t : Nat) : Prop where
  hit : firing (frame x t) n
  quiet : ∀u<t,¬firing (frame x u) n

variable {x : Row} {n p k t : Nat} {q : Carry} {v : Trace}

theorem localWord (x : Row) (n t : Nat) :
    firing (frame x t) n ↔
    ∀i : Nat,i<11 → run x t (↑t-↑n-↑i)=(1209:Nat).testBit i := by
  unfold firing Data Ruler.frame
  constructor <;> intro h i l
  · rw [show (↑t-↑n-↑i:Int)= -↑(n+i:Nat)+↑t by omega]
    exact h i l
  rw [show (-↑(n+i:Nat)+↑t:Int)= ↑t-↑n-↑i by omega]
  exact h i l

theorem equal (s : Data x n p) (h : Data x n k) : p%2^11=k%2^11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : i<11
  · rw [←s i l,←h i l]
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

/-- The incoming trit fixes the inverse of one eleven-ray update. -/
theorem back (g : Data (frame x 1) n (tick q p)) (h : trit x n 0=q) :
    Data x n p := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have f := g i hi
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
    rw [Three.drift x 0,Ruler.origin,tick,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,←h] at f
    apply (Bool.xor_left_inj (z:=(x (-↑(n+i:Nat)+1) || x (-↑(n+i:Nat)+2)))).mp
    rw [f]
    congr 1
    symm
    cases i with
    | zero =>
      rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
      cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
    | succ i =>
      cases i with
      | zero =>
        rw [show -↑(n+1:Nat)+1=(-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2=(1-↑n:Int) by omega,ih 0 (by omega) (by omega)]
        cases x (1-↑n) <;> cases x (2-↑n) <;>
          simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
      | succ i =>
        have z (a : Nat) (l : a≤3) : a.testBit (i+2)=false := by
          apply Nat.testBit_lt_two_pow
          exact Nat.lt_of_lt_of_le (by omega : a<2^2)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [show -↑(n+(i+2):Nat)+1=(-↑(n+(i+1):Nat):Int) by omega,
          show -↑(n+(i+2):Nat)+2=(-↑(n+i:Nat):Int) by omega,
          ih (i+1) (by omega) (by omega),ih i (by omega) (by omega),
          z _ (by split <;> first | decide | split <;> decide)]
        simp

def can : Nat → Nat → Bool
  | 0,p => decide (p%2^11=355)
  | j+1,p => can j (tick cold p) || can j (tick warm p) || can j (tick hot p)

theorem search (a : Data x n p) (b : Data (frame x t) n 355) : can t p=true := by
  induction t generalizing x p with
  | zero =>
    rw [Ruler.origin] at b
    exact decide_eq_true (equal a b)
  | succ t ih =>
    rw [Nat.add_comm,Ruler.add] at b
    have f := ih (a.next (q:=trit x n 0) rfl) b
    cases h : trit x n 0 <;> rw [h] at f <;> simp [can,f]

theorem startup (a : Data (frame x 6) n 355) (l : t≤6) :
    ¬firing (frame x t) n := by
  intro b
  have u : ∀j : Fin 7,can j symbol=false := by decide +kernel
  rw [show 6=t+(6-t) by omega,Ruler.add] at a
  have g := search b a
  exact Bool.noConfusion (g.symm.trans (u ⟨6-t,by omega⟩))

def clean : Nat → Trace → Bool
  | p,[] => decide (p%2^11≠symbol)
  | p,q::v => decide (p%2^11≠symbol) && clean (tick q p) v

theorem safe (h : clean p v=true) (i : Nat) : evolve p (v.take i)%2^11≠symbol := by
  induction v generalizing i p with
  | nil =>
    rw [clean,decide_eq_true_eq] at h
    rw [List.take_nil]
    exact h
  | cons q v ih =>
    rw [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

def seed := word 136 (Sensor.state false)
def phase (i : Nat) := evolve seed ((periods 2).take (i%928))

theorem verify :
    clean seed (periods 2)=true ∧ evolve seed (periods 2)=seed ∧
    phase 502=355 ∧ tick warm seed=symbol := by
  decide +kernel

theorem step (i : Nat) :
    tick (beat (89+i)) (phase i)=phase (i+1) := by
  have l : i%928<(periods 2).length := by simp [periods];omega
  have e : (periods 2)[i%928]'l=beat (89+i) := by
    simp only [periods,List.getElem_map,List.getElem_range]
    exact beat_congr (by omega)
  have z : evolve seed ((periods 2).take (i%928+1))=tick (beat (89+i)) (phase i) := by
    rw [List.take_succ_eq_append_getElem l,e,evolve,List.foldl_append]
    rfl
  rw [←z,phase]
  by_cases p : i%928=927
  · rw [List.take_of_length_le (by simp [periods];omega),verify.2.1,
      show (i+1)%928=0 by omega]
    rfl
  rw [show (i+1)%928=i%928+1 by omega]

theorem idle (h : ∀i<t,trit x n i=beat (89+(502+i)))
    (z : Data (frame x t) n (phase (502+t))) (u : Nat) (l : u≤t) :
    Data (frame x u) n (phase (502+u)) := by
  induction t with
  | zero =>
    obtain rfl : u=0 := by omega
    exact z
  | succ t ih =>
    by_cases e : u=t+1
    · subst u;exact z
    have f := h t (by omega)
    rw [Quad.Pulse.Beat.Toggle.trit,show t=t+0 by omega,Ruler.add] at f
    have g : trit (frame x t) n 0=beat (89+(502+t)) := f
    rw [Ruler.add,Nat.add_assoc 502 t 1 |>.symm,←step] at z
    exact ih (fun i h' => h i (by omega)) (back z g) (by omega)

theorem first (h : ∀i<t,trit (frame x 6) n i=beat (89+(502+i)))
    (z : Data (frame (frame x 6) t) n (phase (502+t)))
    (w : firing (frame x (6+t+1)) n) :
    First x n (6+t+1) := by
  refine ⟨w,?_⟩
  intro u l
  by_cases j : u≤6
  · have q := idle h z 0 (by omega)
    rw [Ruler.origin,Nat.add_zero,verify.2.2.1] at q
    exact startup q j
  rw [show u=6+(u-6) by omega,Ruler.add]
  intro f
  have e := equal (idle h z (u-6) (by omega)) f
  exact safe verify.1 ((502+(u-6))%928) e

end Sentry
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
