import Rule30.LampRelayRun

/-!
A computable eventually periodic tail for any prescribed finite
rewind. The inverse transducer carries only two bits. Sample these
at five successive copies of a period to find a repeated state.
This argument allows the period to change with the distance.
-/
namespace Rule30.Quick.LampRelay

open Decade (Rail Pair pairs pull rewind Schedule)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

structure Tail (r : Rail) where
  offset : Nat
  period : Nat
  pos : 0<period
  cycle : ∀ i, r (i+period+offset)=r (i+offset)

namespace Tail

variable {r : Rail}

private def collision (s : Nat → Pair) : Nat × Nat :=
  if s 0=s 1 then (0,1) else
  if s 1=s 2 then (1,1) else
  if s 0=s 2 then (0,2) else
  if s 2=s 3 then (2,1) else
  if s 1=s 3 then (1,2) else
  if s 0=s 3 then (0,3) else
  if s 3=s 4 then (3,1) else
  if s 2=s 4 then (2,2) else
  if s 1=s 4 then (1,3) else (0,4)

private theorem found (s : Nat → Pair) :
    let m := collision s
    0<m.2 ∧ m.1+m.2≤4 ∧ s m.1=s (m.1+m.2) := by
  have last : ∀ a b c d e : Pair, a≠b → b≠c → a≠c → c≠d → b≠d →
    a≠d → d≠e → c≠e → b≠e → a=e := by
      let state : Pair → Fin 4 := fun x =>
        if x.1 then (if x.2 then 3 else 2) else (if x.2 then 1 else 0)
      have eq : ∀ {x y : Pair}, state x=state y → x=y := by
        rintro ⟨u,v⟩ ⟨w,t⟩
        unfold state
        cases u <;> cases v <;> cases w <;> cases t <;> simp
      have z : ∀ i j k l m : Fin 4, i≠j → j≠k → i≠k → k≠l → j≠l → i≠l →
          l≠m → k≠m → j≠m → i=m := by decide +kernel
      intro a b c d e u v w x y f g h k
      exact eq (z (state a) (state b) (state c) (state d) (state e)
        (fun q => u (eq q)) (fun q => v (eq q)) (fun q => w (eq q))
        (fun q => x (eq q)) (fun q => y (eq q)) (fun q => f (eq q))
        (fun q => g (eq q)) (fun q => h (eq q)) (fun q => k (eq q)))
  dsimp only [collision]
  repeat' first | split | solve | constructor;decide;constructor;decide;assumption
  exact ⟨by decide,by decide,last (s 0) (s 1) (s 2) (s 3) (s 4)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)⟩

private theorem many (h : Tail r) (k j : Nat) :
    r (j+k*h.period+h.offset)=r (j+h.offset) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,h.cycle,ih]

private theorem loop (h : Tail r) (c : Pair) (i d : Nat)
    (e : pairs r c (i*h.period+h.offset)=pairs r c ((i+d)*h.period+h.offset))
    (j : Nat) : pairs r c (j+d*h.period+(i*h.period+h.offset))=
      pairs r c (j+(i*h.period+h.offset)) := by
  induction j with
  | zero => rw [Nat.zero_add,Nat.zero_add,Nat.add_mul] at * <;>
      rw [show d*h.period+(i*h.period+h.offset)=i*h.period+d*h.period+h.offset by omega,e]
  | succ j ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,pairs,pairs,ih,
      ←Nat.add_assoc,←Nat.add_assoc,h.many,h.many,h.many]

def back (h : Tail r) (c : Pair) : Tail (pull r c) :=
  let s := fun j => pairs r c (j*h.period+h.offset)
  let m := collision s
  { offset := m.1*h.period+h.offset
    period := m.2*h.period
    pos := Nat.mul_pos (found s).1 h.pos
    cycle := fun i => congrArg Prod.fst (h.loop c m.1 m.2 (found s).2.2 i) }

def before (h : Tail r) (f : Schedule) (t : Nat) : (k : Nat) → Tail (rewind r f t k)
  | 0 => h
  | k+1 => (h.before f (t+1) k).back (f t)

theorem mod (h : Tail r) (i : Nat) : r (i%h.period+h.offset)=r (i+h.offset) := by
  have e := h.many (i/h.period) (i%h.period)
  rw [Nat.mul_comm (i/h.period),Nat.mod_add_div] at e
  exact e.symm

end Tail

def finalTail : Tail rail where
  offset := 0
  period := 7
  pos := by decide
  cycle := fun i => by
    rw [Nat.add_zero,Nat.add_zero,rail,show 6+(i+7)=13+i by omega]
    exact (common true i).symm

def leftTail (n : Nat) : Tail (panel n) :=
  (finalTail.before control 0 21).before Seven.Jump.schedule 0 (Seven.Jump.time n)

end Rule30.Quick.LampRelay
