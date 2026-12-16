import Rule30.CompassTriadFinite
/-!
A finite-state observer reading suffixes of one common stream.
The transition can vary arbitrarily with the global clock.
The absent state latches a positive report permanently.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}

structure Entry (m : Nat) where
  start : Nat
  init : Fin m

abbrev Filter (m : Nat) := Nat → Fin m → Option (Fin m)

variable (d : Filter m) (x y : Entry m)

def path : Nat → Option (Fin m)
  | 0 => some x.init
  | t+1 => if t<x.start then some x.init else (path t).bind (d t)

def Hit := ∃ t, path d x t=none
def Meets := ∃ t, x.start≤t ∧ y.start≤t ∧ path d x t=path d y t

theorem prior (t : Nat) (a : t≤x.start) : path d x t=some x.init := by
  cases t with
  | zero => rfl
  | succ t => rw [path,if_pos (by omega)]

theorem later (t : Nat) (a : x.start≤t) :
    path d x (t+1)=(path d x t).bind (d t) := by rw [path,if_neg (by omega)]

theorem latch {t : Nat} (h : path d x t=none) (k : Nat) :
    path d x (t+k)=none := by
  have u : x.start<t := by
    apply Nat.lt_of_not_ge
    intro g
    rw [prior _ _ _ g] at h
    contradiction
  induction k with
  | zero => exact h
  | succ k ih => rw [←Nat.add_assoc,later _ _ _ (by omega),ih];rfl

theorem symm (e : Meets d x y) : Meets d y x := by
  obtain ⟨t,l,r,g⟩ := e
  exact ⟨t,r,l,g.symm⟩

theorem join {t : Nat} (a : x.start≤t) (b : y.start≤t)
    (e : path d x t=path d y t) (k : Nat) :
    path d x (t+k)=path d y (t+k) := by
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,later _ _ _ (by omega),later _ _ _ (by omega),ih]

theorem carries (e : Meets d x y) (h : Hit d x) : Hit d y := by
  obtain ⟨t,a,b,u⟩ := e
  obtain ⟨k,f⟩ := h
  refine ⟨t+k,?_⟩
  rw [←join _ _ _ a b u,Nat.add_comm,latch _ _ f]

end Rule30.Copper.GuardSuffix
