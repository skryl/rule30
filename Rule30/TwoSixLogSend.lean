import Rule30.TwoSixLogInput

/-!
Sequential writes. Old log symbols and the entire raw header
are preserved. A telescoping estimate bounds the total delay
using the final frontier address alone.
-/
namespace Rule30.Two.Six.Log
open Ray.Field (Board)

def send (s : Board) (o : Nat) (v : List Nat) :=
  v.foldl (fun b d => write b o d) s

def budget (o j : Nat) := 9*2^(address o j)

structure Sent (s t : Board) (o : Nat) (w v : List Nat) : Prop where
  result : Holds t o (w++v)
  keep : ∀ j<address o w.length, t.read j=s.read j
  time : ∃ k, v.length≤k ∧ k+budget o w.length≤budget o (w++v).length ∧ t=s.after k

variable {s t : Board} {o d : Nat} {w v : List Nat}

theorem legal_both : legal (w++v) ↔ legal w ∧ legal v := by
  exact List.forall_mem_append

theorem legal_cons : legal (d::w) ↔ d<7 ∧ legal w := by simp [legal]

theorem budget_step (o k : Nat) : budget o (k+1)=budget o k+63*2^(address o k) := by
  rw [budget,budget,show address o (k+1)=address o k+3 by unfold address;omega,
    Nat.pow_add,show 2^3=8 from rfl];omega

theorem Holds.tight (h : Holds s o w) (_l : d<7) :
    delay s o d+budget o w.length≤budget o (w++[d]).length := by
  rw [List.length_append,List.length_singleton,budget_step]
  have e := (responses h.good (address o w.length) d).1
  have g := Nat.mul_le_mul_left (2^(address o w.length))
    (show rounds s (address o w.length) d≤63 by omega)
  rw [delay,h.limit,Nat.mul_comm 63]
  omega

theorem send_cons (s : Board) (o d : Nat) (v : List Nat) :
    send s o (d::v)=send (write s o d) o v := by simp only [send,List.foldl_cons]

theorem Holds.sent (h : Holds s o w) (l : legal v) :
    Sent s (send s o v) o w v := by
  induction v generalizing s w with
  | nil => exact ⟨by rw [List.append_nil];exact h,fun _ _ => rfl,
      0,by simp,by simp,by rw [after_zero];rfl⟩
  | cons d v ih =>
    rw [send_cons]
    obtain ⟨a,b⟩ := legal_cons.mp l
    obtain ⟨f,g,t,u,e,c⟩ := ih (h.write a) b
    rw [List.append_assoc,List.singleton_append] at f e
    have p := (h.cost a).1
    have q := h.tight a
    refine ⟨f,?_,delay s o d+t,by simp only [List.length_cons];omega,by omega,?_⟩
    · intro j z
      exact (g j (by unfold address at z ⊢;simp only [List.length_append,List.length_singleton];omega)).trans
        (h.kept _ z)
    rw [←after_add]
    exact c

theorem send_append (s : Board) (o : Nat) (a b : List Nat) :
    send s o (a++b)=send (send s o a) o b := by simp only [send,List.foldl_append]

theorem Sent.previous (a : Sent s t o w v) (j : Nat) (l : j<w.length) :
    cell t o j=cell s o j := by
  rw [cell,cell,a.keep _ (by unfold address;omega),a.keep _ (by unfold address;omega),
    a.keep _ (by unfold address;omega)]

end Rule30.Two.Six.Log
