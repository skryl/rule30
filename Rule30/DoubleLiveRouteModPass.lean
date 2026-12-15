import Rule30.DoubleLiveRouteModMachine

/-!
Count the ordinary instructions of the machine, including every
individual increment and each zero branch. This identifies the
controller read from the physical window with an actually reached
configuration of the source machine.
-/
namespace Rule30.Two.Scale.Modular

variable {c : Code} {k d x y n : Nat}

def amount (c : Code) (k d : Nat) := rate (power c) (quick c k d)
def entry (c : Code) (k d : Nat) := check c k d (mass c k d) 0 false
def start (c : Code) (n : Nat) := check c 0 n n 0 false
def cost (c : Code) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d =>
    cost c k (2*d)+((amount c k (2*d)+2)*(mass c k (2*d)/2)+1)

theorem credits (i : Fin (amount c k d)) :
    iterateSource (step (program c)) (add c k d x y i) (amount c k d-i.val)=
      check c k d x (y+1) false := by
  have aux (t : Nat) (j : Fin (amount c k d)) (e : j.val+t=amount c k d) :
      iterateSource (step (program c)) (add c k d x y j) t=check c k d x (y+1) false := by
    induction t generalizing j with
    | zero => have := j.isLt;omega
    | succ t ih =>
      rw [iterateSource,add,credit,received,pay]
      split
      · rename_i h
        rw [Nat.add_assoc]
        exact ih ⟨j.val+1,h⟩ (by dsimp;omega)
      have l : t=0 := by unfold amount at e;omega
      subst t
      unfold amount at e
      rw [iterateSource,Nat.add_assoc,e,← Nat.mul_succ,turn]
      rfl
  exact aux _ i (Nat.add_sub_of_le (Nat.le_of_lt i.isLt))

theorem pair (c : Code) (k d x y : Nat) :
    iterateSource (step (program c)) (check c k d (x+2) y false)
      (amount c k d+2)=check c k d x (y+1) false := by
  rw [iterateSource,check,test,taken]
  change iterateSource _ (check c k d (x+1) y true) (amount c k d+1)=_
  rw [iterateSource,check,test,taken]
  exact credits (c:=c) (k:=k) (d:=d) (x:=x) (y:=y) ⟨0,rate_pos _ _⟩

theorem pairs (c : Code) (k d x y count : Nat) :
    iterateSource (step (program c)) (check c k d (x+2*count) y false)
      ((amount c k d+2)*count)=check c k d x (y+count) false := by
  induction count generalizing y with
  | zero => simp [iterateSource]
  | succ count ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.mul_succ,Nat.add_comm _ (amount c k d+2),
      then_more,pair,ih,show y+1+count=y+(count+1) by omega]

theorem mass_even (c : Code) (k d : Nat) :
    mass c k (2*d)=2*(mass c k (2*d)/2) := by
  have := parity c k (2*d);omega

theorem transfer (c : Code) (k d : Nat) (l : 0<d) :
    iterateSource (step (program c)) (entry c k (2*d))
      ((amount c k (2*d)+2)*(mass c k (2*d)/2)+1)=entry c (k+1) d := by
  have g : 0<mass c k (2*d) :=
    Nat.mul_pos (Nat.pow_pos (base_pos _)) (by omega)
  have h := mass_even c k d
  obtain ⟨y,e⟩ : ∃ y, mass c k (2*d)/2=y+1 := ⟨mass c k (2*d)/2-1,by omega⟩
  have q := advance c k d
  rw [e] at q h
  have p := pairs c k (2*d) 0 0 (y+1)
  rw [Nat.zero_add,Nat.zero_add,← h] at p
  rw [e,entry,then_more,p,iterateSource,iterateSource,next_check q,entry,mass_next,e]

theorem reached (c : Code) (k d : Nat) (l : 0<d) (e : n=2^k*d) :
    iterateSource (step (program c)) (start c n) (cost c k d)=entry c k d := by
  induction k generalizing d with
  | zero =>
    simp at e
    subst n
    simp [start,cost,entry,mass,growth,iterateSource]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at e
    rw [cost,then_more,ih (2*d) (by omega) e,transfer _ _ _ l]

def oddCost (c : Code) (k d y : Nat) := cost c k d + ((amount c k d+2)*y + 1)

theorem arrived (e : n=2^k*d) (h : mass c k d=2*y+1) :
    iterateSource (step (program c)) (start c n) (oddCost c k d y)=
      check c k d 0 y true := by
  have l : 0<d := by
    by_cases a : d=0
    · simp [mass,a] at h
    omega
  have p := pairs c k d 1 0 y
  rw [Nat.add_comm 1,Nat.zero_add,← h] at p
  rw [oddCost,then_more,reached _ _ _ l e,entry,then_more,p,iterateSource,iterateSource,
    check,test,taken]
  rfl

end Rule30.Two.Scale.Modular
