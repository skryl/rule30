import Rule30.WatchHeadCanalLandingPattern

/-! With a common prefix, the two sparse taps determine the next
letter or its absence. This uses only the rank stride and gives no
bound on spatial gaps between the taps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Pattern
open Fast (Clock)
open Compass.Pulse (Word)
variable (q : Clock) (j : Nat) (s : Word)

def high (u : Word) := u.headD false
def head (r : Nat) (u : Word) :=
  q.row (Queue.launch j u) (q.tap (j+3*r+1))
def guard (r : Nat) (u : Word) :=
  q.row (Queue.launch j u) (q.tap (j+3*r+2))
def lights (r : Nat) (u : Word) :=
  head q j r u=true ∧ guard q j r u=true

theorem date (u : Word) :
    Queue.launch j (s++u)=Queue.launch j s+2^(j+3*s.length)*Queue.body u := by
  rw [Queue.launch,Queue.extend,Queue.launch,Nat.add_right_comm]
  rfl

theorem payload (u : Word) :
    head q j s.length (s++u)=(head q j s.length s ^^ high u) := by
  cases u with
  | nil => simp [high]
  | cons b u =>
    rw [head,head,date,Queue.body,
      show 4+2*b.toNat+8*Queue.body u=2*(2+b.toNat+4*Queue.body u) by omega,
      ←Nat.mul_assoc,←Nat.pow_succ,q.stride]
    cases b <;> simp [high,show 4*Queue.body u%2≠1 by omega,
      show (3+4*Queue.body u)%2=1 by omega]

theorem zero (u : Word) :
    guard q j s.length (s++false::u)=(!guard q j s.length s) := by
  rw [guard,guard,date,Queue.body,
    show 4+2*Bool.toNat false+8*Queue.body u=4*(1+2*Queue.body u) by simp;omega,
    ←Nat.mul_assoc,show 4=2^2 by decide,←Nat.pow_add,q.stride,
    decide_eq_true (by omega),Bool.xor_true]

theorem one (u : Word) :
    guard q j s.length (s++true::u)=guard q j s.length (s++[true]) := by
  rw [guard,guard,date,date,Queue.body,Queue.body,Queue.body,
    show 4+2*Bool.toNat true+8*Queue.body u=(4+2*Bool.toNat true+8*0)+8*Queue.body u by omega,
    Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc (2^(j+3*s.length)) 8,
    show 8=2^3 by decide,←Nat.pow_add]
  exact q.periodic _ _ _ _ (q.decrease _)

theorem sameHead {u v : Word}
    (a : lights q j s.length (s++u)) (b : lights q j s.length (s++v)) :
    u.head?=v.head? := by
  have h := a.1.trans b.1.symm
  rw [payload,payload] at h
  have e : high u=high v := by
    cases z : head q j s.length s <;> simp [z] at h <;> exact h
  have g := a.2.trans b.2.symm
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons y v =>
      cases y
      · rw [List.append_nil,zero] at g
        simp at g
      cases e
  | cons x u =>
    cases v with
    | nil =>
      cases x
      · rw [List.append_nil,zero] at g
        simp at g
      cases e
    | cons y v =>
      change x=y at e
      rw [e]
      rfl

theorem suffix (u v : Word) (l : s.length+v.length<16)
    (a : ∀r<16,lights q j r (s++u)) (b : ∀r<16,lights q j r (s++v)) : u=v := by
  induction v generalizing s u with
  | nil =>
    have h := sameHead q j s (a _ (by omega)) (b _ (by omega))
    cases u
    · rfl
    cases h
  | cons y v ih =>
    rw [List.length_cons] at l
    have h := sameHead q j s (a _ (by omega)) (b _ (by omega))
    cases u with
    | nil => cases h
    | cons x u =>
      simp at h
      subst x
      have e := ih (s++[y]) u (by simp;omega)
        (by simpa [List.append_assoc] using a) (by simpa [List.append_assoc] using b)
      rw [e]

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
