import Rule30.CanalBallotGate

/-! Checks with a finite eastern interval, including a possible
literal intervention at the edge of a generated signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate

open Repetition (Follows)
set_option Elab.async false
set_option maxRecDepth 6144
set_option maxHeartbeats 6000000

def Match (x : Row) (d : Int) (k t z : Nat) :=
  ∀ i ≤ d+↑k, x i = lay d t z i

variable {x y : Row} {d : Int} {a b u v : Bool} {k t z j n w : Nat}

private theorem table : ∀ i : Fin 423, ∀ a b : Bool,
    (word a b).testBit i.val =
      if i.val=51 then a else if i.val=53 then b else ground 11 (532-i.val) := by
  decide +kernel

def Input (x : Row) (d : Int) (a b : Bool) :=
  ∀ i ≤ d+423, x i=board d a b i

theorem ready (d : Int) (a b : Bool) : Input (board d a b) d a b := fun _ _ => rfl

theorem Input.start (h : Input x d a b) : Match x d 423 11 (word a b) := by
  intro i l
  rw [h _ (by omega),board]
  by_cases r : i≤d
  · obtain ⟨u,rfl⟩ : ∃ u : Nat, i=d-↑u := ⟨(d-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),Poll.seaLower,lower]
  obtain ⟨u,rfl⟩ : ∃ u : Nat, i=d+1+↑u := ⟨(i-d-1).toNat,by omega⟩
  rw [upper,show (word a b).testBit u=_ from table ⟨u,by omega⟩ a b,
    Poll.sea,show ((d-(d+1+↑u))%533).toNat=532-u by omega]
  simp only [show d+1+↑u=d+52 ↔ u=51 by omega,show d+1+↑u=d+54 ↔ u=53 by omega]

theorem Match.read (h : Match x d k t z) (l : j<k) : x (d+1+↑j)=z.testBit j := by
  rw [h _ (by omega),upper]

private theorem mask (z j i : Nat) (u : Bool) :
    (alter z j u).testBit i=(z.testBit i ^^ (decide (i=j) && u)) := by
  rw [alter,Nat.testBit_xor]
  cases u
  · simp
  rw [Bool.toNat_true,show 1 <<< j=2^j by simp [Nat.shiftLeft_eq],Nat.testBit_two_pow]
  simp [eq_comm]

theorem Match.edited (h : Match x d k t z) (j : Nat) (u : Bool) :
    Match (switch x (d+1+↑j) u) d k t (alter z j u) := by
  intro i l
  rw [switch,h i l]
  by_cases r : i≤d
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.xor_false,lay,lay,
      if_pos r,if_pos r]
  obtain ⟨s,rfl⟩ : ∃ r : Nat,i=d+1+↑r := ⟨(i-d-1).toNat,by omega⟩
  rw [upper,upper,mask]
  by_cases e : s=j
  · rw [e]
    simp
  rw [decide_eq_false e,decide_eq_false (by omega)]

theorem Match.run (h : Match x d k t z) (s : Nat) (i : Int) (l : i+↑s ≤ d+↑k) :
    Rule30.run x s i=Rule30.run (lay d t z) s i := by
  induction s generalizing i with
  | zero => exact h i (by omega)
  | succ s ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem Match.trace (h : Match x d k t z)
    (q : Canal.trace (lay d t z) d t n) (l : n≤k) : Canal.trace x d t n := by
  constructor
  · intro r b
    constructor
    · intro i
      rw [h.run r _ (by omega),(q.1 r b).1]
    rw [hit,h.run r _ (by omega),h.run r _ (by omega)]
    exact (q.1 r b).2
  intro i
  rw [h.run n _ (by omega),q.2]

theorem Match.play (h : Match x d k t z) (q : toward n t z w=true) (l : n≤k) :
    Canal.trace x d t n ∧ Match (Rule30.run x n) d (k-n) (t+n) w := by
  obtain ⟨r,y,e,g⟩ := inspected q d
  have b : y=w := beq_iff_eq.mp e
  subst y
  refine ⟨h.trace r l,?_⟩
  intro i r
  rw [h.run n _ (by omega),g]

theorem Match.emit (h : Match x d k t z) (q : inspect sends n t z=true) (l : n+16≤k) :
    Canal.trace x d t n ∧ Pulse (Rule30.run x n) d := by
  obtain ⟨r,g⟩ := signal q d
  refine ⟨h.trace r (by omega),?_,?_⟩
  · intro i
    rw [h.run n _ (by omega),g.1]
  intro i r
  rw [h.run n _ (by omega),g.2 _ r]

theorem Match.lock (h : Match x d k t z) (q : inspect sleeps n t z=true) (l : n+11≤k) :
    Canal.trace x d t n ∧ Locked (Rule30.run x n) d (t+n) := by
  obtain ⟨r,y,e,g⟩ := inspected q d
  rw [sleeps,decide_eq_true_eq] at e
  have u := h.trace r (by omega)
  refine ⟨u,u.2,y%2^11,e,?_⟩
  intro i p
  rw [h.run n _ (by omega),g,upper,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate
