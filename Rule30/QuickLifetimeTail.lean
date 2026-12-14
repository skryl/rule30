import Rule30.QuickLifetime

/-!
The left background has spatial period 2145. A shift by 143 cells
compensates for eight inverse ticks. An arbitrary string of 31
boundary pairs rejoins the same background within 286 cells.
-/
namespace Rule30.Quick.Lifetime
open Decade (Rail Pair pairs pull rewind Schedule)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem skew (t i : Nat) : field (t+7) (i+143+16)=field t (i+16) := by
  induction i generalizing t with
  | zero =>
    have p : column (0+143+16)=(20145,2777) := by decide +kernel
    have q : column (0+16)=(12701,22805) := by decide +kernel
    simp only [field,p,q]
    have a : ∀ d : Fin 15,
        ((20145:Nat).testBit ((d.val+7)%15),(2777:Nat).testBit ((d.val+7)%15))=
          ((12701:Nat).testBit d.val,(22805:Nat).testBit d.val) := by decide +kernel
    have b := a ⟨t%15,by omega⟩
    simp only [show (t%15+7)%15=(t+7)%15 by omega] at b
    exact b
  | succ i ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.succ_add i 16,backward,backward t (i+16),ih,
      ground,show t+7+1=t+1+7 by omega,ih]
    rfl

def background (i : Nat) := ground 11 (i+16)

private theorem repeat_shift (k t i : Nat) :
    field (t+7*k) (i+143*k+16)=field t (i+16) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc i,skew,ih]

theorem periodic (i : Nat) : background (i+2145)=background i := by
  have a := repeat_shift 15 11 i
  exact congrArg Prod.fst a

theorem background_mod (i : Nat) : background (i%2145)=background i := by
  by_cases h : i<2145
  · rw [Nat.mod_eq_of_lt h]
  rw [show i%2145=(i-2145)%2145 by omega,background_mod (i-2145),
    ←periodic,show i-2145+2145=i by omega]
termination_by i

private def cut (d : Nat) :=
  ((0x8f4662b11803e5d8e36e35596c75fab1389443a08e46d2b1387e3518894421a090340e00:Nat)
    >>> (9*d))%512

private theorem sync : ∀ d : Fin 31,
    cut d.val≤cut (d.val+1) ∧ ∀ c b : Bool,
    pairs (fun i => ground (56-d.val) (i+cut d.val+16)) (c,b)
      (cut (d.val+1)-cut d.val) = field (56-(d.val+1)) (cut (d.val+1)+16) := by
  decide +kernel

private def At (r : Rail) (a d : Nat) :=
  ∀ i, cut d≤i → r (i+a)=ground (56-d) (i+16)

private theorem back {r : Rail} {a d : Nat} (h : At r a d) (l : d<31) (p : Pair) :
    At (pull r p) a (d+1) := by
  have c : cut d≤cut (d+1) := (sync ⟨d,l⟩).1
  let q := pairs r p (cut d+a)
  have u (j : Nat) : pairs r p (j+cut d+a)=
      pairs (fun i => ground (56-d) (i+cut d+16)) q j := by
    induction j with
    | zero => rw [Nat.zero_add];rfl
    | succ j ih =>
      rw [Nat.succ_add,Nat.succ_add,pairs,ih,h _ (by omega)];rfl
  have y := u (cut (d+1)-cut d)
  rw [Nat.sub_add_cancel c] at y
  have f : pairs r p (cut (d+1)+a)=field (56-(d+1)) (cut (d+1)+16) :=
    y.trans ((sync ⟨d,l⟩).2 q.1 q.2)
  have g (j : Nat) : pairs r p (j+cut (d+1)+a)=field (56-(d+1)) (j+cut (d+1)+16) := by
    induction j with
    | zero => rw [Nat.zero_add];exact f
    | succ j ih =>
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,pairs,ih,h _ (by omega),backward (56-(d+1)) (j+cut (d+1)+16),
        show 56-(d+1)+1=56-d by omega]
  intro i hi
  have z := g (i-cut (d+1))
  rw [Nat.sub_add_cancel hi] at z
  exact congrArg Prod.fst z

def Aligned (r : Rail) (a : Nat) := ∀ i, r (i+a)=background i

private theorem many {r : Rail} {a : Nat} (h : Aligned r a) (f : Schedule)
    (t n : Nat) (l : n≤31) : At (rewind r f t n) a n := by
  induction n generalizing t with
  | zero => exact fun i _ => h i
  | succ n ih =>
    rw [rewind]
    exact back (ih _ (by omega)) l _

def Effect (n m : Nat) :=
  ∀ (r : Rail) (a : Nat), Aligned r a → ∀ (f : Schedule) (t : Nat),
    Aligned (rewind r f t n) (a+m)

private theorem unit (n : Nat) (l : n=1 ∨ n=31) : Effect n 286 := by
  intro r a h f t i
  rw [show i+(a+286)=i+286+a by omega,many h _ _ n (by omega) _ (by
    have : cut 1≤286 ∧ cut 31≤286 := by decide
    rcases l with rfl|rfl <;> omega)]
  have p := congrArg Prod.fst (repeat_shift 2 11 i)
  rcases l with rfl|rfl <;> exact p

private theorem oct : Effect 8 143 := by
  intro r a h f t i
  rw [show i+(a+143)=i+143+a by omega,many h _ _ 8 (by decide) _ (by
    have : cut 8≤143 := by decide
    omega)]
  exact congrArg Prod.fst (skew 11 i)

private theorem split (r : Rail) (f : Schedule) (t m n : Nat) :
    rewind r f t (m+n)=rewind (rewind r f (t+m) n) f t m := by
  induction m generalizing t with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,rewind,rewind,ih,show t+1+m=t+(m+1) by omega]

theorem Effect.add {n m k l : Nat} (p : Effect n m) (q : Effect k l) : Effect (n+k) (m+l) := by
  intro r a h f t
  rw [split,show a+(m+l)=a+l+m by omega]
  exact p _ _ (q _ _ h _ _) _ _

theorem Effect.mul {n m : Nat} (p : Effect n m) (k : Nat) : Effect (n*k) (m*k) := by
  induction k with
  | zero => exact fun _ _ h _ _ => h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.add p

theorem short : Effect 24 429 := oct.mul 3

theorem series (n : Nat) : Effect (Seven.Jump.time n) (39897+715*n) := by
  have p := unit 31 (by decide)
  have q := unit 1 (by decide)
  have y := ((p.mul 136).add short).add (q.mul 2)
  have z := (p.mul 2).add oct
  have u := y.add (z.mul n)
  rw [show 31*136+24+1*2=4242 by decide,show 31*2+8=70 by decide,
    show 286*136+429+286*2=39897 by decide,show 286*2+143=715 by decide] at u
  unfold Seven.Jump.time
  exact u

end Rule30.Quick.Lifetime
