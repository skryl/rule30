import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayLayout

/-!
Read trit markers in ordinary space and time. On the diagnostic path a
single changed cell is the only difference at the intervention time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x : Tape} {n i j k t : Nat} {b d u : Bool} {v : Nat → Row} {z : Int} {p : Trace}

def Frames (v : Nat → Row) (t : Nat) (x : Tape) :=
  ∀ s r : Nat, v (t+s) (↑(t+s:Nat)-↑r)=steps x s r

theorem natural (x : Tape) (t : Nat) :
    Frames (Rule30.run (RingScan.row x)) t (steps x t) := by
  intro s r
  rw [sample,steps_add]

theorem Frames.next (h : Frames v t x) (k : Nat) :
    Frames v (t+k) (steps x k) := by
  intro s r
  rw [Nat.add_assoc,←steps_add]
  exact h _ _

private theorem translate {y w : Row} (a : Int) (h : ∀z,y (a+z)=w z) (t : Nat) (i : Int) :
    Rule30.run y t (a+i)=Rule30.run w t i := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      show a+i-1=a+(i-1) by omega,Int.add_assoc,ih,ih,ih]

theorem edit (x : Tape) (t n : Nat) (u : Bool) :
    Frames (changed (Rule30.run (RingScan.row x)) t (↑t-↑(n+10:Nat)) u)
      t (alter (steps x t) n u) := by
  have e (i : Int) :
      setBit (Rule30.run (RingScan.row x) t) (↑t-↑(n+10:Nat)) u (↑t+i)=
      RingScan.row (alter (steps x t) n u) i := by
    by_cases q : i>0
    · rw [setBit,if_neg (by omega),RingScan.blank _ _ q]
      have f := Cascade.ahead _ 0 (RingScan.blank x) t (-i) (by omega)
      rw [Cascade.frame,show (0:Int)+↑t- -i=↑t+i by omega] at f
      exact f
    obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [setBit,RingScan.row,if_neg q,Int.neg_neg,show (j:Int).toNat=j by omega,
      alter,show ↑t+ -(j:Int)=↑t-↑j by omega,sample]
    split <;> split <;> first | rfl | omega
  intro s r
  rw [changed,if_neg (by omega),Nat.add_sub_cancel_left,
    show (↑(t+s:Nat):Int)-↑r=↑t+(↑s-↑r) by omega,translate _ e,sample]

def View (v : Nat → Row) : Nat → Int → Trace → Prop
  | _,_,[] => True
  | t,z,q::p => symbol (v t) z=q ∧ View v (t+1) (z+1) p

theorem Frames.view (h : Frames v t x) (l : 2≤n) (p : Trace) :
    View v t (↑t-↑n+1) p ↔ Future x n p := by
  induction p generalizing t x with
  | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | cons q p ih =>
    have g (r : Nat) : v t (↑t-↑r)=x r := h 0 r
    have e : symbol (v t) (↑t-↑n+1)=state (push x) n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_comm 2 k,Growth.decode,symbol,
        show (↑t:Int)-↑(k+2:Nat)+1=↑t-↑(k+1:Nat) by omega,
        show (↑t:Int)-↑(k+1:Nat)+1=↑t-↑k by omega,g,g]
      rfl
    rw [View,e,future_cons,show (↑t:Int)-↑n+1+1=↑(t+1:Nat)-↑n+1 by omega,ih (h.next 1)]
    rfl

theorem View.nth (h : View v t z p) (l : i<p.length) :
    symbol (v (t+i)) (z+↑i)=p[i] := by
  induction p generalizing t z i with
  | nil => contradiction
  | cons q p ih =>
    rw [View] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega,show z+↑(i+1:Nat)=z+1+↑i by omega,
        List.getElem_cons_succ]
      exact ih h.2 (by simp at l;omega)

theorem View.pulse (h : View v t z (traceOut b d)) :
    v (t+3) (z+3)=enabled b d ∧ (Pulse v t (z+12) ↔ enabled b d=true) := by
  have l : ∀b d,3<(traceOut b d).length := by decide +kernel
  have g : ∀b d,decide ((traceOut b d)[3]'(l b d)=hot)=enabled b d := by
    intro b d;cases b <;> cases d <;> rfl
  have top (w : Row) (r : Int) : w r=decide (symbol w r=hot) := by
    unfold symbol trit
    cases w r <;> cases w (r+1) <;> rfl
  have f : v (t+3) (z+3)=enabled b d := by
    rw [top (v (t+3)) (z+3),show (3:Int)=↑(3:Nat) by rfl]
    simp only [h.nth (l b d),g]
  refine ⟨f,?_,?_⟩
  · intro p
    have e : symbol (v (t+3)) (z+3)=hot := by
      have a := p 3
      rw [show z+12-12+↑((3:Fin 12).val)=z+3 by omega] at a
      exact a
    rw [←f,top (v (t+3)) (z+3)]
    simp only [e]
    rfl
  intro e i
  rw [Int.add_sub_cancel]
  have u : (enabled b d).toNat=1 := by rw [e];rfl
  rw [traceOut,u] at h
  have j : i.val<history.reverse.length := by change i.val<12;omega
  change View v t z (history.reverse++fork b d) at h
  rw [h.nth (by rw [List.length_append];omega : i.val<(history.reverse++fork b d).length),
    List.getElem_append_left j]

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
