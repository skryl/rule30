import Rule30.ComplexityWindow

/-!
A finite path in the graph of allowed predecessor windows may have
transient ends. The two ranks give separate bounds on the discarded
prefix and suffix. No cyclicity of this path is assumed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Field.Lift.Window
open Carry Shadow.Control

def Span (tab : Keys) (a : Ray) (s n : Nat) :=
  ∀ t, s ≤ t → t ≤ s+n → tab.has (word a t 22) = true

def Before (u : Data) (a : Ray) (t : Nat) := u.pre (word a t 21)
def After (u : Data) (a : Ray) (t : Nat) := u.post (word a t 21)

structure Edge (u : Data) (a : Ray) (t : Nat) : Prop where
  left : min 34 (Before u a (t+1)+1) ≤ Before u a t
  right : min 12 (After u a t+1) ≤ After u a (t+1)
  keep : 34 ≤ Before u a (t+1) → 12 ≤ After u a t → u.back.has (word a t 22) = true

variable {u : Data} {a : Ray} {b : Bool} {m s t : Nat}

theorem preceding (a : Ray) (t : Nat) :
    digit (a t)*3^21+word a (t+1) 22/3=word a t 22 := by
  rw [show 22=21+1 by rfl,rest,show 21+1=1+21 by rfl,extend a t 1 21]
  simp [word]

theorem edge (p : u.Valid) (l : Legal a) (q : u.Clean a)
    (h : Span u.back (move a b) s (m+47)) (lo : s ≤ t) (hi : t < s+(m+47)) :
    Edge u a (t+1) := by
  have g := choose (Keys.test p.preimage (h (t+1) (by omega) hi)) (move a b t)
  rw [preceding,h _ lo (by omega)] at g
  have e := checked (b:=b) l (t:=t) (n:=22) (f:=u.admits) g
  simp only [Data.admits,Data.notAvoid q,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at e
  rw [show 22=21+1 by rfl] at e
  rw [nextWord a (t+1) 21,rest a (t+1) 21] at e
  refine ⟨e.1.1,e.1.2,?_⟩
  intro x y
  exact e.2.resolve_left (fun z => z.elim (Nat.not_lt_of_le x) (Nat.not_lt_of_le y))

theorem before (h : ∀ j, s < j → j ≤ s+(m+47) → Edge u a j)
    (k : Nat) (lo : s < t) (hi : t+k ≤ s+(m+47)+1) : min 34 k ≤ Before u a t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    have r := ih (t:=t+1) (by omega) (by omega)
    have e := (h t lo (by omega)).left
    omega

theorem after (h : ∀ j, s < j → j ≤ s+(m+47) → Edge u a j)
    (k : Nat) (lo : s+k < t) (hi : t ≤ s+(m+47)+1) : min 12 k ≤ After u a t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      have r := ih (t:=t) (by omega) (by omega)
      have e := (h t (by omega) (by omega)).right
      omega

theorem earlier (p : u.Valid) (l : Legal a) (q : u.Clean a)
    (h : Span u.back (move a b) s (m+47)) : Span u.back a (s+13) m := by
  have edges : ∀ j, s < j → j ≤ s+(m+47) → Edge u a j := by
    intro j lo hi
    cases j with
    | zero => omega
    | succ j => exact edge p l q h (by omega) hi
  intro j lo hi
  exact (edges j (by omega) (by omega)).keep
    (before edges 34 (by omega) (by omega)) (after edges 12 (by omega) (by omega))

theorem startAt {tab : Keys} (g : Data.start tab=true) (t : Nat) :
    tab.has (word clock t 22) = true := by
  rw [←Book.shiftClock t]
  exact entry (f:=fun j => tab.has (word clock j 22)) g (Nat.zero_le _) (by omega)

theorem later (p : u.Valid) (h : u.front.has (word a (t+1) 22) = true)
    (g : u.back.has (word (move a b) (t+1) 22) = true) :
    u.front.has (word (move a b) (t+1) 22) = true := by
  have e := Keys.test p.image h
  simp only [Data.checkFront,Bool.and_eq_true] at e
  have q : u.opens (word a (t+1) 22) (move a b t).bit = true := by
    cases (move a b t).bit
    · exact e.1.2
    exact e.2
  simp only [Data.opens,advanced,g,Bool.not_true,Bool.false_or] at q
  exact q

/-- A single matching bit suffices if the input to this ray has period twelve. -/
theorem inheritCycle (l : Cycle a 12) (h : (move a b (t+12)).bit=(move a b t).bit) :
    Cycle (move a b) 12 := by
  have one (i : Nat) :
      ((move a b (i+1+12)).bit=(move a b (i+1)).bit) ↔
      ((move a b (i+12)).bit=(move a b i).bit) := by
    rw [show i+1+12=i+12+1 by omega,derivative a b (i+12),derivative a b i,
      show i+12+1=i+1+12 by omega,l (i+1)]
    exact Bool.xor_left_inj
  have same (i : Nat) :
      ((move a b (i+12)).bit=(move a b i).bit) ↔
      ((move a b (0+12)).bit=(move a b 0).bit) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (one i).trans ih
  intro i
  have bit := (same i).mpr ((same t).mp h)
  exact unique _ _ bit (by rw [openBit,openBit,bit,l])

theorem clocked (p : u.Valid) (l : Cycle a 12)
    (h : u.front.has (word (move a b) t 22) = true) : Cycle (move a b) 12 := by
  have e := Keys.test p.image h
  simp only [Data.checkFront,Bool.and_eq_true,beq_iff_eq] at e
  have k := e.1.1
  have z : word (move a b) t (10+12)/3^12=word (move a b) t 10 := by
    rw [extend,Nat.mul_comm,Nat.add_comm,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (bound _ _ _),
      Nat.zero_add]
  change last (word (move a b) t (10+12))=last (word (move a b) t (10+12)/3^12) at k
  rw [z,show 10+12=21+1 by rfl,top,show 10=9+1 by rfl,top,
    show t+21=t+9+12 by omega] at k
  exact inheritCycle (t:=t+9) l (congrArg Carry.bit k)

theorem inside (p : u.Valid) (x : Tape) (n : Nat)
    (h : Span u.back (ray x n) s (47*n)) :
    ∀i≤n,Cycle (ray x i) 12 ∧ u.front.has (word (ray x i) (s+13*n) 22) = true := by
  induction n generalizing s with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    exact ⟨initial,startAt p.launch _⟩
  | succ n ih =>
    rw [Nat.mul_succ] at h
    have q := Data.pristine p.legalAtStart p.legalStep x n
    have a := earlier p (legal x n) q (b:=x n) h
    have r := ih a
    rw [show s+13+13*n=s+13*(n+1) by omega] at r
    intro i hi
    by_cases v : i ≤ n
    · exact r i v
    rw [show i=n+1 by omega,ray]
    have z := r n (Nat.le_refl _)
    have m : u.front.has (word (move (ray x n) (x n)) (s+13*(n+1)) 22) = true := by
      have k := h (s+13*(n+1)) (by omega) (by omega)
      obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s+13*(n+1) by omega)
      rw [eq,Nat.add_comm 1 t] at k z ⊢
      exact later p z.2 k
    exact ⟨clocked p z.1 m,m⟩

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
