import Rule30.TwoRenewCompareWord

/-!
A fixed-width sequence of comparisons. The first matching pair produces
the only possible hit. Every later comparison retains the hit packet.
The operands are two independent arrays of unsigned integers.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (Device State)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Recurrent (frame)

abbrev Values := Nat → Nat

def batch (n : Nat) (f g : Values) : Nat → Device
  | 0 => Device.skip
  | k+1 => (batch n f g k).seq (compareAt (f k) (g k) n)

def passed (n : Nat) (f g : Values) := won (fun _ => true) (fun i => equal (f i) (g i) n)

def Earliest (n : Nat) (f g : Values) (i : Nat) :=
  equal (f i) (g i) n=true ∧ ∀ j, j<i → equal (f j) (g j) n≠true

def time (n i : Nat) := 13*stride n*i
def event (n i : Nat) := time n i+130*n

theorem time_step (n i : Nat) : time n (i+1)=time n i+13*stride n := Nat.mul_succ _ _

theorem event_lt (n : Nat) {i k : Nat} (l : i<k) : event n i<time n k := by
  have u : time n (i+1)≤time n k := Nat.mul_le_mul_left _ l
  rw [time_step] at u
  unfold event
  unfold stride at u
  omega

theorem passed_iff (n : Nat) (f g : Values) (k : Nat) :
    passed n f g k=true ↔ ∃ i, i<k ∧ equal (f i) (g i) n=true := by
  simp only [passed,won_iff,Joint,true_and]

theorem early (n : Nat) (f g : Values) (i : Nat) :
    Earliest n f g i ↔ passed n f g i=false ∧ equal (f i) (g i) n=true := by
  rw [←Bool.not_eq_true,passed_iff,Earliest]
  exact ⟨fun h => ⟨fun ⟨j,l,d⟩ => h.2 j l d,h.1⟩,
    fun h => ⟨h.2,fun j l d => h.1 ⟨j,l,d⟩⟩⟩

theorem batch_cost (n : Nat) (f g : Values) (k : Nat) :
    (batch n f g k).cost=stride n*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [batch,Device.cost_seq,ih,compare_cost,Nat.mul_succ]

theorem result (n : Nat) (f g : Values) (k : Nat) :
    (batch n f g k).action 4=level (passed n f g k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batch,Device.apply_seq,ih,compare_action,passed,won,Bool.true_and]

variable {n k i j t : Nat} {x y : Row} {f g : Values}

theorem active (h : (batch n f g k).Live x y 4) (l : i<k) :
    ∃ z, (compareAt (f i) (g i) n).Live (frame x (stride n*i)) z
      (level (passed n f g i) true) := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    rw [batch] at h
    by_cases e : i=k
    · subst i
      have a := h.split.2
      rw [batch_cost,result] at a
      exact ⟨_,a⟩
    exact ih h.split.1 (by omega)

theorem visible (h : (batch n f g k).Live x y 4) (l : i<k) (p : j<n) :
    let d : Int := -6*↑(stride n*i)-60*j
    run x (time n i+(130*j+26)) (d-13)=(f i).testBit j ∧
    run x (time n i+(130*j+78)) (d-37)=(g i).testBit j := by
  obtain ⟨_,e⟩ := active h l
  have a := read_bits e.split.1 p
  have u : frame x (stride n*i)=fun j => run x (time n i) (j-6*↑(stride n*i)) := by
    funext z
    rw [frame,time,Nat.mul_assoc]
  simp only [u,Recurrent.translate,←run_add] at a
  dsimp only
  rw [←a.1,←a.2]
  constructor <;> congr 1 <;> omega

theorem watch (h : (batch n f g k).Live x y 4) (l : t<time n k) :
    pulse x t ↔ ∃ i, t=event n i ∧ Earliest n f g i := by
  let d := 13*stride n
  have p : 0<d := by unfold d stride;omega
  let i := t/d
  have r : i<k := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm];exact l)
  obtain ⟨_,b⟩ := active h r
  have c := hit b (t:=t%d) (Nat.mod_lt _ p)
  have a : time n i+t%d=t := Nat.div_add_mod _ _
  have z : 13*(stride n*i)+t%d=t := by rw [←Nat.mul_assoc];exact a
  rw [pulse,←Marker.Kind.first.advance,z,←early] at c
  rw [pulse,c]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨i,by unfold event;omega,v⟩
  rintro ⟨j,u,v⟩
  have b : t%d<d := Nat.mod_lt _ p
  have q : 130*n<d := by unfold d stride;omega
  have e : i=j := by
    rcases Nat.lt_trichotomy i j with w|w|w
    · have m : time n (i+1)≤time n j := Nat.mul_le_mul_left _ w
      rw [time_step] at m
      unfold event at u
      change t%d<13*stride n at b
      omega
    · exact w
    have := event_lt n w
    omega
  subst j
  unfold event at u
  exact ⟨by omega,v⟩

end Rule30.Two.Renewal.Compare
