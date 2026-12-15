import Rule30.TwoPrimeSimulation

/-!
Two counters with only strictly expanding operations. A control
can double the register, try to exchange one factor 2 for a 3,
or try to exchange one factor 3 for a 5. An unsuccessful test
doubles and takes the second exit. The extra factors 5 are inert.
-/
namespace Rule30.Two.Expand
variable {Q : Type} {p : Q → Instr Q} {c : Config Q} {d : Detector}

inductive Order (Q : Type)
  | double (u : Q)
  | even (yes no : Q)
  | triple (yes no : Q)
  | halt
  deriving DecidableEq, Repr

abbrev State (Q : Type) := Q × Nat

def Order.apply (op : Order Q) (s : State Q) : State Q :=
  match op with
  | .double u => (u,2*s.2)
  | .even u v => if s.2%2=0 then (u,3*(s.2/2)) else (v,2*s.2)
  | .triple u v => if s.2%3=0 then (u,5*(s.2/3)) else (v,2*s.2)
  | .halt => s

def tick (a : Q → Order Q) (s : State Q) := (a s.1).apply s
def done (a : Q → Order Q) (s : State Q) := a s.1=.halt

inductive Site (Q : Type)
  | head (q : Q)
  | move (q : Q)
  | pop (q : Q)
  | clear (q : Q)
  deriving DecidableEq, Repr

def table (p : Q → Instr Q) : Site Q → Order (Site Q)
  | .head q =>
    match p q with
    | .incX u => .double (.head u)
    | .incY u => .double (.move u)
    | .decX u v => .even (.pop u) (.clear v)
    | .decY u v => .triple (.head u) (.clear v)
    | .halt => .halt
  | .move q => .even (.head q) (.head q)
  | .pop q => .triple (.head q) (.head q)
  | .clear q => .even (.pop q) (.pop q)

def number (x y k : Nat) := Prime.pack x y * 5^k

def encode (c : Config Q) (k : Nat) : State (Site Q) :=
  (.head c.pc,number c.x c.y k)

def cost (p : Q → Instr Q) (c : Config Q) :=
  match p c.pc with
  | .incX _ => 1
  | .incY _ => 2
  | .decX _ _ => if c.x=0 then 3 else 2
  | .decY _ _ => if c.y=0 then 3 else 1
  | .halt => 0

def spent (p : Q → Instr Q) (c : Config Q) :=
  match p c.pc with
  | .decX _ _ | .decY _ _ => 1
  | _ => 0

theorem positive (x y k : Nat) : 0<number x y k :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))

theorem xmore (x y k : Nat) : number (x+1) y k=2*number x y k := by
  rw [number,number,Prime.incX,Nat.mul_assoc]

theorem ymore (x y k : Nat) : number x (y+1) k=3*number x y k := by
  rw [number,number,Prime.incY,Nat.mul_assoc]

theorem extra (x y k : Nat) : number x y (k+1)=5*number x y k := by
  rw [number,number,Nat.pow_succ];ac_rfl

theorem even (x y k : Nat) : number x y k%2=0 ↔ x≠0 := by
  induction k with
  | zero => simpa [number] using Prime.testX x y
  | succ k ih => rw [extra];omega

theorem triple (x y k : Nat) : number x y k%3=0 ↔ y≠0 := by
  induction k with
  | zero => simpa [number] using Prime.testY x y
  | succ k ih => rw [extra];omega

theorem change2 (x y k : Nat) : 3*(number (x+1) y k/2)=number x (y+1) k := by
  rw [xmore,ymore,Nat.mul_div_cancel_left _ (by decide)]

theorem change3 (x y k : Nat) : 5*(number x (y+1) k/3)=number x y (k+1) := by
  rw [ymore,extra,Nat.mul_div_cancel_left _ (by decide)]

theorem injective {x y i u v j : Nat} (e : number x y i=number u v j) :
    x=u ∧ y=v ∧ i=j := by
  induction x generalizing u with
  | succ x ih =>
    cases u with
    | zero => have h := (even _ y i).mpr (Nat.succ_ne_zero x);rw [e,even] at h;contradiction
    | succ u =>
      rw [xmore,xmore] at e
      obtain ⟨r,a⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e)
      exact ⟨congrArg Nat.succ r,a⟩
  | zero =>
    have a : u=0 := by
      by_cases h : u=0
      · exact h
      have b := (even u v j).mpr h
      rw [←e,even] at b;contradiction
    subst u
    refine ⟨rfl,?_⟩
    induction y generalizing v with
    | succ y ih =>
      cases v with
      | zero => have h := (triple 0 _ i).mpr (Nat.succ_ne_zero y);rw [e,triple] at h;contradiction
      | succ v =>
        rw [ymore,ymore] at e
        obtain ⟨r,a⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) e)
        exact ⟨congrArg Nat.succ r,a⟩
    | zero =>
      have b : v=0 := by
        by_cases h : v=0
        · exact h
        have t := (triple 0 v j).mpr h
        rw [←e,triple] at t;contradiction
      subst v
      simp [number,Prime.pack] at e
      have f {i j : Nat} : 5^i≤5^j ↔ i≤j := Nat.pow_le_pow_iff_right (by decide : 1<5)
      exact ⟨rfl,Nat.le_antisymm (f.mp (Nat.le_of_eq e)) (f.mp (Nat.le_of_eq e.symm))⟩

end Rule30.Two.Expand
