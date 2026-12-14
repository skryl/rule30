import Rule30.PortWriteGateLeft

/-!
A one-bit end marker in the inverse image makes histories disjoint,
even across different times and different input lengths. The decoder
uses a finite snapshot. There is no assertion here that the controller
reads all of this history.
-/
namespace Rule30.PortWrite.Gate

def pad (v : Bits) : Bits
  | 0 => false
  | i+1 => v i

def frame (r s t : Bool) (v : Bits) := input r s t (coast (pad v) 14)

def saved (x : Bits) := suffix (join x) 9

theorem incoming (r s t : Bool) (v : Bits) :
    suffix (frame r s t v) 9=coast (pad v) 14 :=
  (entry _ _ _ _).2.2.2.2

theorem closed (x : Bits) : suffix (next x) 9=coast (saved x) 14 := by
  have commute (n : Nat) : suffix (coast (join x) n) 9=coast (saved x) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [coast,coast,←ih]
      funext i
      simp only [suffix,flow,Nat.add_assoc]
  rw [action,commute]

theorem contents (x : Bits) : saved x 0=true ∧ suffix (saved x) 7=x := by
  constructor
  · rfl
  funext i
  rw [suffix,saved,suffix,join,if_neg (by omega),show 9+(7+i)-16=i by omega]


variable {v w : Bits} {m n : Nat}

theorem pad_limit (h : limit v m) : limit (pad v) (m+1) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => rw [pad,h _ (by omega)]

theorem frame_limit (h : limit v m) (r s t : Bool) : limit (frame r s t v) (m+10) := by
  intro i hi
  rw [frame,input,if_neg (by omega),(pad_limit h).coasting 14 _ (by omega)]

theorem saved_limit (h : limit v m) : limit (saved v) (m+7) := by
  intro i hi
  rw [saved,suffix,join,if_neg (by omega),h _ (by omega)]

theorem recover (h : limit v m) (r s t : Bool) :
    decode (suffix (frame r s t v) 9) (m+1) 14=pad v := by
  rw [incoming,(pad_limit h).restored]

theorem previous (h : limit v m) :
    decode (suffix (next v) 9) (m+7) 14=saved v := by
  rw [closed,(saved_limit h).restored]

theorem unique (h : limit v m) (q : limit w n) (t : Nat)
    (e : coast v t=coast w t) : v=w := by
  have a : limit v (m+n) := fun j hj => h j (by omega)
  have b : limit w (m+n) := fun j hj => q j (by omega)
  rw [←a.restored t,e,b.restored]


theorem boundary (h : limit v m) (q : limit w n) (r s t : Bool) :
    frame r s t v≠next w := by
  intro e
  have u := congrArg (fun x => suffix x 9) e
  dsimp only at u
  rw [incoming,closed] at u
  have a := congrFun (unique (pad_limit h) (saved_limit q) _ u) 0
  rw [pad,(contents w).1] at a
  contradiction

theorem cancel (h : limit v m) (q : limit w n) (e : next v=next w) : v=w := by
  have a := congrArg (fun x => suffix x 9) e
  dsimp only at a
  rw [closed,closed] at a
  have b := unique (saved_limit h) (saved_limit q) _ a
  exact (contents v).2.symm.trans ((congrArg (fun x => suffix x 7) b).trans (contents w).2)

theorem separate (h : limit v m) (q : limit w n)
    (r s t a b c : Bool) (k l : Nat)
    (e : record (frame r s t v) k=record (frame a b c w) l) :
    k=l ∧ frame r s t v=frame a b c w := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨rfl,e⟩
    | succ l =>
      rw [advance] at e
      exact False.elim (boundary h (bounded (frame_limit q _ _ _) l) r s t e)
  | succ k ih =>
    rw [advance] at e
    cases l with
    | zero => exact False.elim (boundary q (bounded (frame_limit h _ _ _) k) a b c e.symm)
    | succ l =>
      rw [advance] at e
      obtain ⟨a,u⟩ := ih l (cancel (bounded (frame_limit h _ _ _) k)
        (bounded (frame_limit q _ _ _) l) e)
      exact ⟨congrArg Nat.succ a,u⟩

end Rule30.PortWrite.Gate
