import Rule30.GridRevisitPhaseForkWakeSubtractRoundOrbit

/-!
The fixed point of the diagonal supply is ultimately periodic.
There are at most four to the power of the lap duration generator
states, independently of the actual execution or initial control.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
open LampStop.Borrow.Triple
open LampStop.Borrow.Triple.Chain
open Diagonal (Digit Tape)
set_option maxHeartbeats 2400000

def Repeats (u : Tape) (b p : Nat) := ∀k,b≤k → u (k+p)=u k
def rank (d : Digit) := 2*d.1.toNat+d.2.toNat
def encodeDigits : List Digit → Nat
  | [] => 0
  | d::v => rank d+4*encodeDigits v

theorem small (d : Digit) : rank d<4 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem bounded (v : List Digit) : encodeDigits v<4^v.length := by
  induction v with
  | nil => decide
  | cons d v ih =>
    have h := small d
    rw [encodeDigits,List.length_cons,Nat.pow_succ];omega

theorem injective {u v : List Digit} (l : u.length=v.length)
    (h : encodeDigits u=encodeDigits v) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons => simp at l
  | cons d u ih =>
    cases v with
    | nil => simp at l
    | cons e v =>
      have a := small d
      have b := small e
      rw [encodeDigits,encodeDigits] at h
      rw [List.length_cons,List.length_cons] at l
      have eq : rank d=rank e := by omega
      have p : d=e := by
        rcases d with ⟨i,j⟩;rcases e with ⟨k,r⟩
        cases i <;> cases j <;> cases k <;> cases r <;> first | rfl | contradiction
      rw [p,ih (v:=v) (by omega) (by omega)]

namespace Stock
variable (s : Stock)

def size := s.body.length+s.lanes.length
def key := encodeDigits (s.body++s.lanes)

theorem preserved (t : Nat) : (s.state t).body.length=s.body.length ∧
    (s.state t).lanes.length=s.lanes.length := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => rw [state,length,depth];exact ih

theorem bound (t : Nat) : (s.state t).key<4^s.size := by
  have z := bounded ((s.state t).body++(s.state t).lanes)
  rw [List.length_append,(s.preserved t).1,(s.preserved t).2] at z
  exact z

theorem equal {i j : Nat} (h : (s.state i).key=(s.state j).key) :
    s.state i=s.state j := by
  have e := (s.preserved i).1.trans (s.preserved j).1.symm
  have f := (s.preserved i).2.trans (s.preserved j).2.symm
  have p : (s.state i).body++(s.state i).lanes=(s.state j).body++(s.state j).lanes :=
    injective (by rw [List.length_append,List.length_append,e,f]) h
  have q := congrArg (List.take (s.state i).body.length) p
  rw [List.take_left,e,List.take_left] at q
  rw [q,List.append_cancel_left_eq] at p
  cases a : s.state i with
  | mk v w =>
    cases b : s.state j with
    | mk u z =>
      rw [a,b] at q p
      exact congrArg (fun d => Stock.mk d w) q |>.trans (congrArg (Stock.mk u) p)

theorem periodic : ∃b p,0<p ∧ b+p≤4^s.size ∧ Repeats s.stream b p := by
  obtain ⟨i,j,l,w,g⟩ := Cascade.duplicate _ (fun t => (s.state t).key) s.bound
  have r (t : Nat) : s.state (i+t)=s.state (j+t) := by
    induction t with
    | zero => exact s.equal g
    | succ t ih => exact congrArg next ih
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro k a
  have e := r (k-i)
  rw [show i+(k-i)=k by omega,show j+(k-i)=k+(j-i) by omega] at e
  exact congrArg out e.symm

end Stock

theorem periodic (u : List Job) :
    ∃b p,0<p ∧ b+p≤4^(ticks u) ∧ Repeats (plan u).stream b p := by
  rw [(timing u).1,←size]
  exact (plan u).periodic

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
