import Rule30.ForwardLoomBobbinDriftTimer

/-! Split a requested history into two shorter pieces. Schedule
the second control behind a delay matching the duration of the
first. Reversing the order of the pieces serves the other direction.
Each control disappears completely by its last sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
set_option Elab.async false

def Adapter (outward : Bool) (s u : Tape) :=
  if outward then Sends (flat s.length) u s [] else Sends s u (flat s.length) []

def arrange (outward : Bool) (u v : Tape) :=
  if outward then v++u else u++v

def move (outward : Bool) (p : Digit) :=
  if outward then distance 4 p else distance p 4

def pair (outward : Bool) (p q : Digit) :=
  let now := shifts (move outward p)
  let later := shifts 4++List.replicate (move outward q) (0 : Digit)++[3]
  arrange outward now later

theorem once (d : Bool) (p : Digit) : Adapter d [p] (shifts (move d p)) := by
  cases d <;> simp only [Adapter,Bool.false_eq_true,if_false,if_true,Sends] <;>
    decide +revert +kernel

theorem twice (d : Bool) (p q : Digit) : Adapter d [p,q] (pair d p q) := by
  cases d <;> simp only [Adapter,Bool.false_eq_true,if_false,if_true,Sends] <;>
    decide +revert +kernel

theorem combine {d : Bool} {s t u v w : Tape} (a : Adapter d s u)
    (b : Adapter d t v) (h : Wait s.length w v) :
    Adapter d (s++t) (arrange d u w) := by
  rw [Adapter,List.length_append,flat.add]
  cases d
  · exact (Sends.thenRun a (Sends.empty t)).join (Sends.thenRun h b)
  · exact (Sends.thenRun h b).join (Sends.thenRun a (Sends.empty t))

def plan (outward : Bool) : Nat → Tape → Tape
  | 0,_ => []
  | 1,[] => []
  | 1,[p] => shifts (move outward p)
  | 1,p::q::_ => pair outward p q
  | k+2,s =>
    let a := k-k/2+1
    let b := k/2+1
    arrange outward (plan outward a (s.take (2*a)))
      (delay (a-1) (plan outward b (s.drop (2*a))))
termination_by n _ => n
decreasing_by all_goals omega

theorem planned (d : Bool) (n : Nat) (s : Tape) (l : (s.length+1)/2=n) :
    Adapter d s (plan d n s) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    match n with
    | 0 =>
      have e := List.eq_nil_of_length_eq_zero (show s.length=0 by omega)
      rw [e,plan]
      cases d <;> exact ⟨rfl,rfl⟩
    | 1 =>
      rcases s with _|⟨p,_|⟨q,_|⟨r,w⟩⟩⟩
      · simp at l
      · rw [plan];exact once _ _
      · rw [plan];exact twice _ _ _
      · simp only [List.length_cons] at l;omega
    | k+2 =>
      let a := k-k/2+1
      let b := k/2+1
      have e : (s.take (2*a)).length=2*a := by
        rw [List.length_take];unfold a;omega
      have f := ih a (by unfold a;omega) (s.take (2*a)) (by rw [e];omega)
      have g := ih b (by unfold b;omega) (s.drop (2*a)) (by
        rw [List.length_drop];unfold a b;omega)
      have h := delay_ok (a-1) (plan d b (s.drop (2*a)))
      rw [show 2*(a-1+1)=(s.take (2*a)).length by rw [e];unfold a;omega] at h
      have z := combine f g h
      rw [List.take_append_drop] at z
      rw [plan]
      exact z

theorem scale_split (a b : Nat) (h : b≤a) : a^3+7*b^3≤(a+b)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
  omega

theorem arrange_size (d : Bool) (u v : Tape) :
    (arrange d u v).length=u.length+v.length := by
  cases d <;> simp [arrange,Nat.add_comm]

theorem plan_size (d : Bool) (n : Nat) (s : Tape) : (plan d n s).length≤15*n^3 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    match n with
    | 0 => rw [plan];decide
    | 1 =>
      rcases s with _|⟨p,_|⟨q,w⟩⟩
      · rw [plan];decide
      · rw [plan];clear ih;decide +revert +kernel
      · rw [plan];clear ih w;decide +revert +kernel
    | k+2 =>
      let a := k-k/2+1
      let b := k/2+1
      have l : b≤a := by unfold a b;omega
      have f := ih a (by unfold a;omega) (s.take (2*a))
      have g := ih b (by unfold b;omega) (s.drop (2*a))
      have h := delay_size (a-1) (plan d b (s.drop (2*a)))
      have z := scale_split a b l
      rw [show a+b=k+2 by unfold a b;omega] at z
      have y := Nat.pow_le_pow_left (show max 1 (a-1)≤b by unfold a b;omega) 3
      have t := Nat.pow_le_pow_left (show 1≤b by unfold b;omega) 3
      rw [plan,arrange_size]
      change (plan d a (s.take (2*a))).length+
        (delay (a-1) (plan d b (s.drop (2*a)))).length≤_
      omega

def control (d : Bool) (s : Tape) := plan d ((s.length+1)/2) s

theorem erased (d : Bool) (s : Tape) : Adapter d s (control d s) :=
  planned _ _ _ rfl

theorem cost (d : Bool) (s : Tape) :
    (control d s).length≤15*((s.length+1)/2)^3 := plan_size _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
