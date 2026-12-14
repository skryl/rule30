import Rule30.MarkerContact

/-!
A finite block carried on the leading edge of a signal returns to
its original phase after a bounded number of periods of the track.
Only the two immediately preceding bits drive the transport.
-/
namespace Rule30.Marker
open RightMemory Cascade Motion

def ghost (t : Nat) (i : Int) :=
  col (9*(101-(t/10)%101)+(5+i).toNat-t%10) (t%10)

theorem ghost_repeat (t : Nat) (i : Int) : ghost (t+1010) i=ghost t i := by
  rw [ghost,ghost,show (t+1010)/10%101=t/10%101 by omega,
    show (t+1010)%10=t%10 by omega]

def train (v : Tape) : Nat → Int → Bool
  | 0,i => if i<0 then ghost 0 i else v i.toNat
  | t+1,i => if i<0 then ghost (t+1) i else
      localRule (train v t i) (train v t (i-1)) (train v t (i-2))

theorem train_ghost (v : Tape) (t : Nat) (i : Int) (hi : i<0) :
    train v t i=ghost t i := by
  cases t <;> rw [train,if_pos hi]

theorem train_repeat (v : Tape) (w t : Nat) (i : Int) (hi : i<w) :
    train v (t+1010*2^w) i=train v t i := by
  induction w generalizing t i with
  | zero =>
    have e : i<0 := by omega
    rw [Nat.pow_zero,Nat.mul_one,train_ghost _ _ _ e,train_ghost _ _ _ e,ghost_repeat]
  | succ w ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,←Nat.add_assoc]
    by_cases lt : i<0
    · rw [ih _ _ (by omega),ih _ _ (by omega)]
    apply toggle_period (fun t => train v t i)
      (fun t => train v t (i-1) || train v t (i-2))
    · intro k
      rw [train,if_neg lt]
      rfl
    intro k
    rw [ih _ _ (by omega),ih _ _ (by omega)]

def Payload (x : Row) (k w : Nat) (v : Tape) :=
  ∀ i : Nat, i<w → x (launch k-i)=v i

variable {x y : Row} {b : Bool} {k w : Nat} {v : Tape}

private theorem drive (h : Ready y 0 b) (s : Same x y (launch k)) (sync : k%101=0)
    (t : Nat) (ht : t≤10*k) (i : Int) (lo : -2≤i) (hi : i<0) :
    frame x (launch k) t i=ghost t i := by
  let n := 9*(k-t/10)+(5+i).toNat-t%10
  rw [frame,s.later _ _ (by omega)]
  have e : launch k+↑t-i=↑(t/10:Nat)-↑n := by unfold launch n;omega
  rw [e,position h,ghost,mod_col n,mod_col (9*(_-_)+_-_)]
  congr 1
  unfold n
  omega

theorem transport (h : Ready y 0 b) (s : Same x y (launch k)) (sync : k%101=0)
    (q : Payload x k w v) (t : Nat) (ht : t≤10*k) (i : Int) (lo : -2≤i) (hi : i<w) :
    frame x (launch k) t i=train v t i := by
  induction t generalizing i with
  | zero =>
    by_cases lt : i<0
    · rw [train_ghost _ _ _ lt,drive h s sync _ ht i lo lt]
    rw [train,if_neg lt,frame,run,Int.natCast_zero,Int.add_zero]
    have e := q i.toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0≤i)] at e
  | succ t ih =>
    by_cases lt : i<0
    · rw [train_ghost _ _ _ lt,drive h s sync _ ht i lo lt]
    rw [train,if_neg lt,update,ih (by omega) i lo hi,ih (by omega) (i-1) (by omega) (by omega),
      ih (by omega) (i-2) (by omega) (by omega)]
    rfl

def spacing (w : Nat) := 101*2^w

theorem returns (h : Ready y 0 b) (s : Same x y (launch k))
    (sync : spacing w ∣ k) (q : Payload x k w v) (i : Nat) (hi : i<w) :
    run x (10*k) (↑k-5-i)=v i := by
  have phase : k%101=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.dvd_mul_right 101 _) sync
  have e := transport h s phase q (10*k) (Nat.le_refl _) i (by omega) (by omega)
  rw [frame,show launch k+↑(10*k:Nat)-↑i=↑k-5-i by unfold launch;omega] at e
  rw [e]
  obtain ⟨r,rfl⟩ := sync
  unfold spacing
  rw [←Nat.mul_assoc,←Nat.mul_assoc,show 10*101=1010 by decide]
  clear s q phase e
  induction r with
  | zero => simp [train,show ¬(i:Int)<0 by omega]
  | succ r ih =>
    rw [Nat.mul_succ,train_repeat v w _ _ (by omega)]
    exact ih

end Rule30.Marker
