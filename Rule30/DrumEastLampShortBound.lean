import Rule30.DrumEastLampShort

/-! Three input occurrences are necessary in the worst case for the
ordinary/controlled/restriction alphabet, even without a limit on
program length. If one branch is bijective, every ordinary slot must
preserve rank. Each conditional slot can then lose at most one state. -/
namespace Rule30.DrumEast.Lamp.Branch.Short
set_option Elab.async false
set_option maxHeartbeats 4000000

def present (f : Pair → Pair) (q : Pair) :=
  f (false,false)==q || f (false,true)==q || f (true,false)==q || f (true,true)==q

def rank (f : Pair → Pair) :=
  (present f (false,false)).toNat+(present f (true,false)).toNat+
    ((present f (false,true)).toNat+(present f (true,true)).toNat)

/-- Restrict the program to the original alphabet. Values from 18
upwards all denote the restriction with the matching polarity. -/
def narrow (k : Nat) := if k<32 then k else 18+k%2

def loss (k : Nat) (d : Bool) (b : Bool) := write (narrow k) d false b==write (narrow k) d true b

def compose (k : Nat) (d : Bool) (f : Pair → Pair) := fun q => step (narrow k) d (f q)

theorem represented (f : Pair → Pair) (q : Pair) : present f q=true ↔ ∃x,f x=q := by
  simp only [present,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨(false,false),h⟩
    · exact ⟨(false,true),h⟩
    · exact ⟨(true,false),h⟩
    exact ⟨(true,true),h⟩
  rintro ⟨⟨a,b⟩,rfl⟩
  cases a <;> cases b <;> simp

theorem imageAt (f : Pair → Pair) (k : Nat) (d b y : Bool) :
    present (compose k d f) (b,y)=
      ((present f (false,b) && (write (narrow k) d false b==y)) ||
       (present f (true,b) && (write (narrow k) d true b==y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [represented,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,compose,step,Prod.mk.injEq]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    cases h : (f x).1
    · exact Or.inl ⟨⟨x,by rw [← h]⟩,rfl⟩
    exact Or.inr ⟨⟨x,by rw [← h]⟩,rfl⟩
  rintro (⟨⟨x,h⟩,rfl⟩|⟨⟨x,h⟩,rfl⟩) <;> exact ⟨x,by rw [h];exact ⟨rfl,rfl⟩⟩

private theorem column : ∀x y a b : Bool,
    let u := ((x && (a==false)) || (y && (b==false))).toNat
    let v := ((x && (a==true)) || (y && (b==true))).toNat
    u+v≤2 ∧ u+v≤x.toNat+y.toNat ∧ x.toNat+y.toNat≤u+v+(a==b).toNat ∧
      (u+v=2 → (a==b)=false) := by decide +kernel

theorem rankBound (f : Pair → Pair) : rank f≤4 := by
  unfold rank
  have u := Bool.toNat_le (present f (false,false))
  have v := Bool.toNat_le (present f (false,true))
  have w := Bool.toNat_le (present f (true,false))
  have x := Bool.toNat_le (present f (true,true))
  omega

theorem change (k : Nat) (d : Bool) (f : Pair → Pair) :
    let n := rank (compose k d f)
    n≤rank f ∧ rank f≤n+(loss k d false).toNat+(loss k d true).toNat ∧
    (n=4 → loss k d false=false ∧ loss k d true=false) := by
  have c (b : Bool) := column (present f (false,b)) (present f (true,b))
    (write (narrow k) d false b) (write (narrow k) d true b)
  have u := c false
  have v := c true
  dsimp only at u v
  simp only [rank,imageAt,loss]
  refine ⟨by omega,by omega,?_⟩
  intro e
  exact ⟨u.2.2.2 (by omega),v.2.2.2 (by omega)⟩

theorem oneLoss (k : Nat) (h : 16≤k) (d : Bool) :
    (loss k d false).toNat+(loss k d true).toNat≤1 := by
  have l : 16≤narrow k := by unfold narrow;split <;> omega
  have u : narrow k<32 := by unfold narrow;split <;> omega
  simp only [loss,write,if_neg (Nat.not_lt.mpr l)]
  by_cases e : narrow k<18
  · simp only [if_pos e]
    cases xor d (negative (narrow k)) <;> decide
  simp only [if_neg e,if_pos u]
  cases xor d (negative (narrow k)) <;> decide

def route (p : Nat → Nat) (d : Bool) : Nat → Pair → Pair
  | 0 => id
  | n+1 => compose (p n) d (route p d n)

def cost (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost p n + if p n<16 then 0 else 1

/-- A branch of full rank forces a lower bound on the other branch. -/
theorem necessary (p : Nat → Nat) (n : Nat) (h : rank (route p false n)=4) :
    4≤rank (route p true n)+cost p n := by
  induction n with
  | zero => rw [route,cost];decide
  | succ n ih =>
    rw [route] at h
    have low := change (p n) false (route p false n)
    have high := change (p n) true (route p true n)
    have z := ih (by have := rankBound (route p false n);omega)
    rw [route,cost]
    split
    · rename_i e
      have g (b : Bool) : loss (p n) true b=loss (p n) false b := by
        simp only [loss,narrow,if_pos (show p n<32 by omega),write,if_pos e]
      obtain ⟨x,y⟩ := low.2.2 h
      rw [g,g,x,y,Bool.toNat_false] at high
      omega
    rename_i e
    have l := oneLoss (p n) (by omega) true
    omega

theorem lower (p : Nat → Nat) (n : Nat) (h : ∀q,route p false n q=q)
    (g : ∀q,route p true n q=(false,false)) : 3≤cost p n := by
  have r : route p false n=id := funext h
  have s : route p true n=fun _ => (false,false) := funext g
  have t := necessary p n (by rw [r];decide)
  rw [s,show rank (fun _ => (false,false))=1 by decide] at t
  omega

theorem upper (f : Transition) : cost (code f) 11≤3 := by
  have h (n : Nat) (l : n≤10) : cost (code f) n=reads (lane f) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [cost,reads,ih (by omega),code,if_neg (show n≠10 by omega)]
  rw [cost,h 10 (by decide),show code f 10=6 by rw [code,if_pos rfl],if_pos (by decide)]
  exact budget f

theorem produced (f : Transition) (d : Bool) (a b : Bool) :
    route (code f) d 11 (a,b)=f d a b := by
  let p : Program := fun i => (code f i,d)
  have r (i : Nat) (l : i≤11) : route (code f) d i (a,b)=state p a b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have b : code f i<32 := by
        rw [code]
        split
        · decide
        have := (legal (lane f) (k:=i) (by omega)).1
        omega
      rw [route,compose,narrow,if_pos b,ih (by omega),state]
  rw [r 11 (by decide)]
  exact transition (j:=0) (f:=f) (d:=d) (p:=p) (fun i _ => by rw [Nat.zero_add]) a b

def clear : Transition := fun d a b => if d then (false,false) else (a,b)

theorem sharp : cost (code clear) 11=3 := by
  have h := lower (code clear) 11
    (by rintro ⟨a,b⟩;exact produced clear false a b)
    (by rintro ⟨a,b⟩;exact produced clear true a b)
  exact Nat.le_antisymm (upper clear) h

end Rule30.DrumEast.Lamp.Branch.Short
