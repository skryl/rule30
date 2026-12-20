import Rule30.BobbinRelayRailTwentyThreeParallelFieldReturnDead

/-!
Any exact return after two Q pulses has already returned after one.
For a finite field require the Q trace to leave unchanged as well.
For an infinite suffix require only that the suffix itself recurs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
open RingScan Carry
open Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open Ripple (history)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {u v : Trace} {l j i k : Nat} {b : Bool}
variable {r : Index}

theorem enter (h : result u b=b) (v : viable k (Profile.cross u b)=true) :
    viable (k+1) u=true := by
  cases b <;> simp [viable,h,v]

theorem continued (r : Index) (k : Nat) : viable k (doubled (label r))=true := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have e : ∀r : Index,route r true≠none ∨ route r false≠none := by decide +kernel
    have s : ∃b : Bool,route r b≠none := by
      rcases e r with p|p
      · exact ⟨true,p⟩
      exact ⟨false,p⟩
    obtain ⟨b,z⟩ := s
    obtain ⟨q,w⟩ := Option.ne_none_iff_exists'.mp z
    have h := forward r b q w
    apply enter (b:=b)
    · have a (u v : Trace) (c : Bool) : result (u++v) c=result v (result u c) := by
        induction u generalizing c with
        | nil => rfl
        | cons i t g => rw [List.cons_append,result,result,g]
      rw [doubled,a,h.1,h.1]
    rw [cross_twice h.1,h.2]
    exact ih q

theorem advances (h : Rest twice x l) (k : Nat) (a : i+k≤l) :
    viable k (walk twice x i)=true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    apply enter (launch h (show i<l by omega))
    exact ih (i:=i+1) (by omega)

theorem through (h : Rest twice x l) (e : walk twice x l=twice)
    (a : i≤l) (k : Nat) : viable k (walk twice x i)=true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le a with p|p
    · rw [p,e,twice,←start]
      exact continued 0 _
    apply enter (launch h p)
    exact ih (i:=i+1) p

def Protected (x : Tape) (l : Nat) :=
  ∀j≤l,viable 33 (walk twice x j)=true

theorem state (h : Protected x l) (a : i≤l) :
    ∃r : Index,walk history x i=label r ∧ walk twice x i=doubled (label r) := by
  induction i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨r,p,q⟩ := ih (by omega)
    have f := h _ a
    rw [walk,q] at f
    obtain ⟨s,w⟩ := progress f
    have t := forward _ _ _ w
    exact ⟨s,by rw [walk,p,t.2],by rw [walk,q,cross_twice t.1,t.2]⟩

theorem single (h : Protected x l) : Rest history x l := by
  intro j a
  obtain ⟨r,p,q⟩ := state h (show j≤l by omega)
  have f := h _ (show j+1≤l from a)
  rw [walk,q] at f
  obtain ⟨s,w⟩ := progress f
  rw [output,p,(forward _ _ _ w).1]

theorem complete {w : Nat} (h : Steady twice twice w l) :
    Steady history history w l := by
  have z : Protected w.testBit l := fun _ a => through (rest h) h.1 a _
  obtain ⟨r,p,q⟩ := state z (Nat.le_refl _)
  have e : ∀r : Index,doubled (label r)=twice → label r=history := by decide +kernel
  exact ⟨p.trans (e r (q.symm.trans h.1)),fun k => fill (single z) _ k.isLt⟩

theorem infinite (h : Repeat.unscan twice x=x) : Stable x := by
  funext i
  apply single (l:=i+1) _ _ (Nat.lt_succ_self i)
  intro j _
  exact advances (l:=j+33) (fun r _ => congrFun h r) 33 (by omega)

theorem margin (h : Rest twice x (l+33)) : Rest history x l :=
  single fun _ a => advances h 33 (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
