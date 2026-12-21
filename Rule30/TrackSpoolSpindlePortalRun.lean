import Rule30.TrackSpoolSpindlePortal

/-!
The first nonalternating trit in real forward time. Both count
parities use a common odd tick. The trit codes which parity arrived.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

def trit (x : Tape) (n t : Nat) := state (push (steps x t)) n
def phase (a : Bool) (k : Nat) := a ^^ decide (k%2=1)
def wave (a : Bool) (k : Nat) := if phase a k then warm else hot
def age (a : Bool) := if a then 24 else 23
def alarm (a : Bool) := if a then hot else cold
def date (i : Nat) := 15*i+age (phase false i)

variable {x : Tape} {n i : Nat} {a b : Bool}

theorem nth {l : Trace} (h : Future x n l) {k : Nat} (p : k<l.length) :
    trit x n k=l[k] := by
  induction l generalizing x k with
  | nil => simp at p
  | cons c l ih =>
    rw [future_cons] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getElem_cons_succ,trit,show k+1=1+k by omega,steps_add]
      exact ih h.2 _

theorem nextPhase (a : Bool) (i : Nat) :
    phase a (i+1)=phase (!a) i := by
  by_cases z : i%2=1
  · simp [phase,z,show (i+1)%2=0 by omega]
  simp [phase,z,show (i+1)%2=1 by omega]

theorem delay (a : Bool) (k : Nat) : wave a (15+k)=wave (!a) k := by
  have h : (15+k)%2=(k+1)%2 := by omega
  unfold wave
  rw [show phase a (15+k)=phase a (k+1) by simp [phase,h],nextPhase]

theorem basic (a : Bool) :
    (∀k : Fin 15,(idle a)[k.val]?=some (wave a k.val)) ∧
    (∀k : Fin (age a),(stop a)[k.val]?=some (wave a k.val)) ∧
    (stop a)[age a]?=some (alarm a) := by
  cases a <;> decide +kernel

theorem sent {s : Trace} {k : Nat} {d : Carry} (h : Future x n s)
    (e : s[k]?=some d) : trit x n k=d := by
  obtain ⟨l,f⟩ := List.getElem?_eq_some_iff.mp e
  exact (nth h l).trans f

theorem signal (l : 2≤n) (w : Window x n 32 (seed a).testBit)
    (h : Primed x n pulse (15*i) (Turn.lead b)) :
    let t := 15*i+age (phase a i)
    (∀k,k<t → trit x (n+32) k=wave a k) ∧
    trit x (n+32) t=alarm (phase a i) := by
  induction i generalizing x a with
  | zero =>
    have e := terminal l w h.mark
    simp only [Nat.mul_zero,Nat.zero_add,show phase a 0=a by cases a <;> rfl]
    exact ⟨fun k u=>sent e ((basic a).2.1 ⟨k,u⟩),sent e (basic a).2.2⟩
  | succ i ih =>
    obtain ⟨r,z,g⟩ := stage l w h
    obtain ⟨p,c⟩ := ih z g
    rw [nextPhase,show 15*(i+1)=15+15*i by omega,Nat.add_assoc]
    refine ⟨?_,?_⟩
    · intro k u
      by_cases e : k<15
      · exact sent r ((basic a).1 ⟨k,e⟩)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      rw [delay,trit,steps_add]
      exact p j (by omega)
    rw [trit,steps_add];exact c

theorem report (l : 2≤n) (w : Window x n 32 (seed false).testBit)
    (h : Primed x n pulse (15*i) (Turn.lead b)) :
    (∀k,k<date i → trit x (n+32) k=wave false k) ∧
    trit x (n+32) (date i)=alarm (phase false i) ∧
    date i%2=1 ∧ trit x (n+32) (date i)≠wave false (date i) := by
  obtain ⟨r,z⟩ := signal l w h
  change trit x (n+32) (date i)=_ at z
  have a : date i%2=1 := by
    unfold date
    by_cases e : i%2=1 <;> simp [age,phase,e] <;> omega
  refine ⟨r,z,a,?_⟩
  rw [z,wave,show phase false (date i)=true by simp [phase,a]]
  cases phase false i <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
