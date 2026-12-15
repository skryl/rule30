import Rule30.ForwardPulsePair
import Rule30.TransitTimedRay

/-!
The only unbounded state of this local receiver consists of two
nonnegative counts. The first counts left moves. The second is a
resettable count of consecutive zeros on the selected ray. It
saturates at the number of left moves. No past bit is stored.
-/
namespace Rule30.ForwardLocal
open Ruler (frame)

def offset (left : Bool) : Int := if left then -1 else 0

structure Meter where
  scene : Row
  zeros : Nat

def advance (h : Nat) (l : Bool) (p : Meter) : Meter :=
  ⟨frame p.scene 1,if p.scene (offset l) then 0 else min h (p.zeros+1)⟩

def sample (h : Nat) (l : Bool) (x : Row) : Nat → Meter
  | 0 => ⟨x,0⟩
  | n+1 => advance h l (sample h l x n)

def signal (h : Nat) (l : Bool) (p : Meter) :=
  p.zeros=h ∧ (l=true → p.scene (-1)=false)

variable {h t k : Nat} {l : Bool} {x : Row}

theorem scene (h : Nat) (l : Bool) (x : Row) (t : Nat) :
    (sample h l x t).scene=frame x t := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih => rw [sample,advance];simp only [ih,←Ruler.add]

theorem bounded (h : Nat) (l : Bool) (x : Row) (t : Nat) :
    (sample h l x t).zeros≤h := by
  cases t
  · exact Nat.zero_le _
  simp only [sample,advance]
  split <;> omega

theorem recent (a : k≤h) :
    k≤(sample h l x t).zeros ↔
      k≤t ∧ ∀ i, t-k≤i → i<t → frame x i (offset l)=false := by
  induction k generalizing t with
  | zero => simp <;> omega
  | succ k ih =>
    cases t with
    | zero => simp [sample]
    | succ t =>
      simp only [sample,advance,scene]
      rw [show t+1-(k+1)=t-k by omega]
      split
      · rename_i e
        constructor
        · omega
        rintro ⟨_,u⟩
        have z := u t (by omega) (by omega)
        rw [e] at z
        contradiction
      rename_i e
      have v := ih (t:=t) (by omega)
      constructor
      · intro z
        obtain ⟨m,u⟩ := v.mp (by omega)
        refine ⟨by omega,?_⟩
        intro i b c
        by_cases n : i=t
        · rw [n]
          simp [e]
        exact u i b (by omega)
      rintro ⟨m,u⟩
      have := v.mpr ⟨by omega,fun i b c => u i b (by omega)⟩
      omega

theorem window (h : Nat) (l : Bool) (x : Row) (t : Nat) :
    signal h l (sample h l x t) ↔ h≤t ∧ ∀ i, t-h≤i →
      i<t+l.toNat → frame x i (offset l)=false := by
  rw [signal,scene,show (sample h l x t).zeros=h ↔ h≤(sample h l x t).zeros by
    have := bounded h l x t;omega,recent (Nat.le_refl _)]
  cases l
  · simp
  simp only [show true.toNat=1 from rfl,offset,if_true,true_implies]
  constructor
  · rintro ⟨⟨k,u⟩,v⟩
    refine ⟨k,?_⟩
    intro i a b
    by_cases e : i=t
    · rw [e];exact v
    exact u i a (by omega)
  rintro ⟨k,u⟩
  exact ⟨⟨k,fun i a b => u i a (by omega)⟩,u t (by omega) (by omega)⟩

end Rule30.ForwardLocal
