import Rule30.ForwardLocalSurvey

/-!
Start from the actual first strobe. A single trip, steered
entirely by local rear measurements, returns the walker at the
required delayed opening. No second bell or prior size survey
is needed.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget launch)
open Pulse (Word)
open ForwardBounce (Desk coast level scale date point)

def Prime (d : Nat) (a : Desk) (t : Nat) :=
  ∃ x b y, Steps (-128) 0 (budget d 1) x ∧ Load d a b x y ∧
    Home 43 (now d b) y (now d (coast d a t))

structure System (d : Nat) (w : Word) (a : Desk) (Ready : Desk → Prop) : Prop where
  fast : Fast (launch 0 w) d Ready
  ready : Ready a
  initial : a.time=1
  origin : a.lag=0

variable {d O t u : Nat} {a b : Desk} {Ready : Desk → Prop} {w : Word}

theorem Prime.unique (f : Fast O d Ready) (g : Prime d a t) (h : Prime d a u) : t=u := by
  obtain ⟨_,_,_,i,j,k⟩ := g
  obtain ⟨_,_,_,i',j',k'⟩ := h
  obtain rfl := i.exact.trans i'.exact.symm
  obtain ⟨rfl,rfl⟩ := j.unique f j'
  have v := k.unique k'
  simp only [now,coast] at v
  exact inject d (by omega)

theorem Prime.forward (g : Prime d a t) : a.time<t := by
  have later {x z : Int} {b c : Desk} (l : Load d b c x z) : now d b<now d c := by
    induction l with
    | last h =>
      cases h with
      | empty m _ n _ => exact Nat.lt_trans (ahead m) (ahead n)
    | step h _ ih =>
      cases h with
      | one m _ => exact Nat.lt_trans (ahead m) ih
      | zero m _ n _ => exact Nat.lt_trans (ahead m) (Nat.lt_trans (ahead n) ih)
  obtain ⟨_,_,_,_,j,k⟩ := g
  have e := later j
  have m {x : Int} {r s} (f : Home 43 r x s) : r≤s := by
    induction f with
    | stop => exact Nat.le_refl _
    | tick _ _ ih => omega
  have v := Nat.lt_of_lt_of_le e (m k)
  by_cases i : t≤a.time
  · have := within d i
    simp only [now,coast] at v
    omega
  omega

theorem System.first (s : System d w a Ready) : launch 0 w+a.time=point false 0 w := by
  rw [s.initial];rfl

theorem System.prime (s : System d w a Ready) :
    ∃ t, Prime d a t ∧ launch 0 w+t=date 0 w := by
  obtain ⟨b,y,l,z,g,h⟩ := s.fast.load s.ready (-128*↑(budget d 1)) s.first
  let t := 16*scale 0 w+1
  have k : now d (coast d a t)=16*budget d (scale 0 w)+budget d 1 := by
    simp only [now,coast,s.origin,t,ForwardDuet.times,rate,Nat.add_zero]
  have j := total d b (launch 0 w)
  rw [z,rate] at j
  have u : now d a=budget d 1 := by simp [now,s.initial,s.origin]
  rw [u,show 2^(3*0)=1 from rfl] at h
  refine ⟨t,⟨_,b,y,?_,l,returnTo (.inr rfl) (by omega) (by omega)⟩,?_⟩
  · simpa using steps (-128) 0 (budget d 1)
  rw [ForwardBounce.date_stage,ForwardBounce.stage_first]
  unfold t
  omega

end Rule30.ForwardLocal
