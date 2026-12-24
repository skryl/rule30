import Rule30.QueueDialCodaBound

/-! Decide whether the reader ever signals. One ordinary prefix
through a record beyond the start is followed by a finite number
of updates of the open-interval summary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {α : Type} {c n : Nat} (F : Feed α c) (D : Reader α n)

def rank (start : Nat) := start.log2+1

def walk : Nat → Stage c n → Stage c n
  | 0 => id
  | k+1 => fun x => evolve F D (walk k x)

def check (start : Nat) :=
  (walk F D (stages c n).size (stage F D start (rank start))).2.1.2

theorem reached (start k : Nat) : start≤edge F (rank start+k) := by
  have h := Nat.lt_log2_self (n:=start)
  exact Nat.le_trans (Nat.le_of_lt h)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      (tall F _))

theorem stepping (start i : Nat) :
    stage F D start (rank start+(i+1))=
      evolve F D (stage F D start (rank start+i)) := by
  rw [←Nat.add_assoc]
  exact stageStep F D start _ (reached F start i)

theorem walked (start k : Nat) :
    walk F D k (stage F D start (rank start))=stage F D start (rank start+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,stepping]
    exact congrArg (evolve F D) ih

theorem captured (start : Nat) :
    check F D start=true ↔ fires F D start := by
  rw [check,walked]
  let T := edge F (rank start+(stages c n).size)
  change (now F D start T).2=true ↔ _
  constructor
  · intro e
    obtain ⟨s,l,_,h⟩ := (hit ..).mp e
    exact ⟨s,l,h⟩
  rintro ⟨s,l,h⟩
  let q := fun i => stage F D start (rank start+i)
  obtain ⟨k,u,f⟩ := recur (stages c n) q (evolve F D) (stepping F D start) s
  have v : s≤edge F (rank start+s) := by
    have := Nat.lt_two_pow_self (n:=rank start+s)
    have := tall F (rank start+s)
    omega
  have e : (q s).2.1.2=true :=
    (hit F D start _).mpr ⟨s,l,v,h⟩
  rw [f] at e
  have a : edge F (rank start+k)≤T :=
    Nat.le_of_dvd (pos F _) (indexed F (Nat.add_le_add_left u _))
  exact sticky F D _ _ _ a e

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
