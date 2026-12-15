import Rule30.WatchHeadBeaconTrigger

/-!
XOR along a complete orbit of i taps equals XOR over the
Boolean cube. Splitting the time interval into two halves pairs
words differing in just the last bit, whatever the initial phase.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fanout (observe)

def change (f : Word → Bool) (u : Word) := f (u++[false]) ^^ f (u++[true])
def cube : Nat → (Word → Bool) → Bool
  | 0, f => f []
  | i+1, f => cube i (change f)

def total (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => total f n ^^ f n

theorem interval (f : Nat → Bool) (a n : Nat) :
    total f (a+n)=(total f a ^^ total (fun i => f (a+i)) n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [←Nat.add_assoc,total,ih,total]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ c)=(a ^^ (b ^^ c)) by decide) _ _ _

theorem combine (f g : Nat → Bool) (n : Nat) :
    total (fun i => f i ^^ g i) n=(total f n ^^ total g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
      by decide) _ _ _ _

theorem split (f : Nat → Bool) (n : Nat) :
    total f (2^(n+1))=total (fun t => f t ^^ f (t+2^n)) (2^n) := by
  rw [Nat.pow_succ,Nat.mul_two,interval,combine]
  simp only [Nat.add_comm]

theorem prefixAt (z : Word) (n t : Nat) (a : n<z.length) :
    observe (z.take (n+1)) t=observe (z.take n) t++[status z n t] := by
  rw [←narrow,←narrow,statusAt _ _ _ a,List.take_succ_eq_append_getElem (by simpa using a)]

theorem halfTurn (z : Word) (n t : Nat) (a : n<z.length) :
    observe (z.take (n+1)) (t+2^n)=observe (z.take n) t++[!status z n t] := by
  rw [prefixAt _ _ _ a,statusFlip _ _ _ a,Nat.add_comm t (2^n),←Fanout.compose,
    Fanout.return_word (z.take n) (2^n) (by simp [Nat.min_eq_left (Nat.le_of_lt a)])]

theorem paired (z : Word) (n t : Nat) (a : n<z.length) (f : Word → Bool) :
    (f (observe (z.take (n+1)) t) ^^ f (observe (z.take (n+1)) (t+2^n)))=
      change f (observe (z.take n) t) := by
  rw [prefixAt _ _ _ a,halfTurn _ _ _ a,change]
  cases status z n t
  · rfl
  exact (show ∀ a b : Bool, (a ^^ b)=(b ^^ a) by decide) _ _

theorem tour (z : Word) (n : Nat) (a : n≤z.length) (f : Word → Bool) :
    total (fun t => f (observe (z.take n) t)) (2^n)=cube n f := by
  induction n generalizing f with
  | zero =>
    rw [Nat.pow_zero,total,total,cube,List.take_zero,instant,Bool.false_xor]
  | succ n ih =>
    rw [split,cube,←ih (by omega)]
    apply congrArg (fun g => total g (2^n))
    funext t
    exact paired z n t a f

theorem vanishes (n : Nat) (f : Word → Bool)
    (h : ∀ u : Word,u.length=n → f u=false) : cube n f=false := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [cube]
    apply ih
    intro u l
    rw [change,h _ (by simp [l]),h _ (by simp [l])]
    rfl

/-- A Boolean function of odd truth-table parity has every
argument essential. The witnesses may differ with the argument. -/
theorem essential (n : Nat) (f : Word → Bool) (h : cube n f=true)
    (k : Nat) (a : k<n) :
    ∃ u v : Word, u.length=k ∧ u.length+v.length+1=n ∧
      f (u++false::v)≠f (u++true::v) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [cube] at h
    by_cases b : k=n
    · subst k
      apply Classical.byContradiction
      intro g
      have e : cube n (change f)=false := by
        apply vanishes
        intro u l
        have d : f (u++[false])=f (u++[true]) :=
          Classical.byContradiction fun x => g ⟨u,[],l,by simp [l],x⟩
        simp [change,d]
      rw [e] at h;contradiction
    obtain ⟨u,v,l,r,d⟩ := ih _ h (by omega)
    apply Classical.byContradiction
    intro g
    have e (c : Bool) : f (u++false::(v++[c]))=f (u++true::(v++[c])) :=
      Classical.byContradiction fun x => g ⟨u,v++[c],l,(by simp;omega),x⟩
    apply d
    simp only [change,List.append_assoc,List.cons_append,e]

end Rule30.HeadBeacon
