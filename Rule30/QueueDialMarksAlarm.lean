import Rule30.QueueDialMarksPath

/-! The external halt instruction arms a raw adjacent pair. Its
first occurrence after arming reports within one tick. This same
pair recurs every two ticks whether or not the program terminates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Two (Config Instr)

def light (x : Row) (s t : Nat) :=
  s≤t ∧ signal x t 1 ∧ ∀u,s≤u → u<t → ¬signal x u 1

def reportAt (n s : Nat) :=
  if (2^n+s)%2=1 then s else s+1

variable (n : Nat) (j : Int)

theorem blink (t : Nat) : signal (field n j) t 1 ↔ (2^n+t)%2=1 := by
  have := Nat.two_pow_pos n
  obtain ⟨i,k,g⟩ := Ruler.decompose (2^n+t) (by omega)
  rw [raw _ _ _ _ _ g]
  cases i with
  | zero => rw [origin,g,Nat.pow_zero,Nat.one_mul];omega
  | succ i =>
    rw [g,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    have := positive i;omega

theorem shines (s t : Nat) : light (field n j) s t ↔ t=reportAt n s := by
  have g : light (field n j) s (reportAt n s) := by
    simp only [light,blink,reportAt]
    split <;> exact ⟨by omega,by omega,fun u l h => by omega⟩
  constructor
  · intro h
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun e => h.2.2 _ g.1 e g.2.1)
      (Nat.le_of_not_gt fun e => g.2.2 _ h.1 e h.2.1)
  rintro rfl;exact g

variable {Q : Type} (p : Q → Instr Q) (q : Q)

def report (x : Row) (k t : Nat) :=
  ∃z,signal x 0 z ∧ ∃u m,path x p 0 ⟨q,z,1⟩ k u m ∧ p m.pc=.halt ∧ light x u t

def halts (x : Row) := ∃k t,report p q x k t

theorem exact (k t : Nat) :
    report p q (field n j) k t ↔
      active p ⟨q,n,0⟩ k ∧ Two.stopped p (iterateSource (Two.step p) ⟨q,n,0⟩ k) ∧
        t=reportAt n (date n p 0 ⟨q,n,0⟩ k) := by
  have a : (⟨q,ray n,1⟩ : Config Q)=marks ⟨q,n,0⟩ := by rw [marks,origin]
  simp only [report,loaded,exists_eq_left,a,invariant,shines]
  constructor
  · rintro ⟨u,m,⟨h,rfl,rfl⟩,e,g⟩
    exact ⟨h,e,g⟩
  rintro ⟨h,e,g⟩
  exact ⟨_,_,⟨h,rfl,rfl⟩,e,g⟩

theorem once {k r t u : Nat} (g : report p q (field n j) k t)
    (h : report p q (field n j) r u) : k=r ∧ t=u := by
  obtain ⟨e,ga,rfl⟩ := (exact ..).mp g
  obtain ⟨f,ha,rfl⟩ := (exact ..).mp h
  have z := Nat.le_antisymm (Nat.le_of_not_gt fun a => e r a ha)
    (Nat.le_of_not_gt fun a => f k a ga)
  subst r;exact ⟨rfl,rfl⟩

theorem equivalent :
    halts p q (field n j) ↔ Halts (Two.step p) (Two.stopped p) ⟨q,n,0⟩ := by
  constructor
  · rintro ⟨k,t,h⟩
    exact ⟨k,((exact ..).mp h).2.1⟩
  rintro ⟨k,e⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : active p ⟨q,n,0⟩ k
    · exact ⟨k,_,(exact ..).mpr ⟨h,e,rfl⟩⟩
    have a : ∃i,i<k ∧ Two.stopped p (iterateSource (Two.step p) ⟨q,n,0⟩ i) := by
      apply Classical.byContradiction
      intro g;exact h fun i l b => g ⟨i,l,b⟩
    obtain ⟨i,l,g⟩ := a
    exact ih i l g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
