import Rule30.RulerCarry

/-!
Four consecutive physical taps give a two-register controller. The same
construction works at every height. The encoding uses fixed polarities
and an optional XOR in the low bit of Y. The X=0 arm subtracts one
modulo four from Y. An earlier write to Y can in turn change X.
-/
namespace Rule30.Ruler.Tapped

abbrev Stream := Nat → Bool
def change (q : Stream) (k : Nat) := q k ^^ q (k+1)
def Anti (q : Stream) (n : Nat) := ∀ k, q (k+n) = !q k

theorem Anti.double {q : Stream} {n : Nat} (h : Anti q n) (k : Nat) :
    q (k+(n+n)) = q k := by rw [← Nat.add_assoc,h,h,Bool.not_not]

theorem Anti.same {q : Stream} {n : Nat} (h : Anti q n) (k : Nat) :
    change q (k+n) = change q k := by
  rw [change,change,show k+n+1=k+1+n by omega,h,h]
  cases q k <;> cases q (k+1) <;> rfl

structure Tracks where
  a : Stream
  b : Stream
  d : Stream
  z : Stream
  a1 : Anti a 1
  b2 : Anti b 2
  d4 : Anti d 4
  z8 : Anti z 8

/-- In increasing tap order the physical bits are A, B, D and Z. -/
structure Code where
  ax : Bool
  by0 : Bool
  dx : Bool
  shear : Bool

def num (lo hi : Bool) := lo.toNat+2*hi.toNat
def Code.X (c : Code) (a d : Bool) := num (a ^^ c.ax) (d ^^ c.dx)
def Code.Y (c : Code) (a b z : Bool) :=
  num ((b ^^ c.by0) ^^ (c.shear && (a ^^ c.ax))) z

namespace Tracks
variable (q : Tracks)

def later (n : Nat) : Tracks where
  a k := q.a (n+k)
  b k := q.b (n+k)
  d k := q.d (n+k)
  z k := q.z (n+k)
  a1 k := by dsimp only; rw [← Nat.add_assoc,q.a1]
  b2 k := by dsimp only; rw [← Nat.add_assoc,q.b2]
  d4 k := by dsimp only; rw [← Nat.add_assoc,q.d4]
  z8 k := by dsimp only; rw [← Nat.add_assoc,q.z8]

def Good :=
  change q.z 2 = !change q.z 0 ∧ change q.z 4 = !change q.z 0 ∧
    change q.z 6 = !change q.z 0

private theorem odd8 (q : Tracks) :
    ((change q.z 0 ^^ change q.z 2 ^^ change q.z 4 ^^ change q.z 6) ^^
     (change q.z 1 ^^ change q.z 3 ^^ change q.z 5 ^^ change q.z 7)) = true := by
  have t : ∀ a b c d e f g h : Bool,
      (((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f) ^^ (g ^^ h)) ^^
       ((b ^^ c) ^^ (d ^^ e) ^^ (f ^^ g) ^^ (h ^^ !a))) = true := by decide +kernel
  have h := t (q.z 0) (q.z 1) (q.z 2) (q.z 3) (q.z 4) (q.z 5) (q.z 6) (q.z 7)
  rw [← q.z8 0] at h
  exact h

private theorem choose4 {a b c d : Bool} (h : (a ^^ b ^^ c ^^ d) = true) :
    (b=(!a) ∧ c=(!a) ∧ d=(!a)) ∨ (c=(!b) ∧ d=(!b) ∧ a=(!b)) ∨
    (d=(!c) ∧ a=(!c) ∧ b=(!c)) ∨ (a=(!d) ∧ b=(!d) ∧ c=(!d)) := by
  decide +revert +kernel

theorem calibrate : ∃ r < 8, (q.later r).Good := by
  have core (j : Nat) (hj : j < 2)
      (h : (change q.z j ^^ change q.z (j+2) ^^
        change q.z (j+4) ^^ change q.z (j+6)) = true) : ∃ r < 8, (q.later r).Good := by
    have agree (m n : Nat) : change (q.later m).z n = change q.z (m+n) := by
      simp [later,change,Nat.add_assoc]
    rcases choose4 h with a | a | a | a
    · refine ⟨j,by omega,?_⟩
      simp only [Good,agree,Nat.add_zero]
      exact a
    · refine ⟨j+2,by omega,?_⟩
      simp only [Good,agree,Nat.add_zero,Nat.add_assoc,show 2+2=4 by rfl,
        show 2+4=6 by rfl,show 2+6=8 by rfl,q.z8.same]
      exact a
    · refine ⟨j+4,by omega,?_⟩
      simp only [Good,agree,Nat.add_zero,show j+4+2=j+6 by omega,
        show j+4+4=j+8 by omega,show j+4+6=j+2+8 by omega,q.z8.same]
      exact a
    · refine ⟨j+6,by omega,?_⟩
      simp only [Good,agree,Nat.add_zero,show j+6+2=j+8 by omega,
        show j+6+4=j+2+8 by omega,show j+6+6=j+4+8 by omega,q.z8.same]
      exact a
  have odd := odd8 q
  rcases (show ∀ a b : Bool, (a ^^ b) = true → a=true ∨ b=true by decide) _ _ odd with h|h
  · exact core 0 (by decide) h
  exact core 1 (by decide) h

def code : Code :=
  ⟨q.a 0,q.b 0 ^^ !change q.z 0,q.d 0,!change q.b 0⟩

def u (n : Nat) := q.a n ^^ q.a 0
def v (n : Nat) := (q.b n ^^ q.code.by0) ^^ (q.code.shear && q.u n)
def w (n : Nat) := q.d n ^^ q.d 0
def X (n : Nat) := num (q.u n) (q.w n)
def Y (n : Nat) := num (q.v n) (q.z n)

theorem raw (n : Nat) :
    q.X n = q.code.X (q.a n) (q.d n) ∧
    q.Y n = q.code.Y (q.a n) (q.b n) (q.z n) := ⟨rfl,rfl⟩

theorem flipU : Anti q.u 1 := by
  intro k
  rw [u,u,q.a1]
  cases q.a k <;> cases q.a 0 <;> rfl

theorem flipV : Anti q.v 2 := by
  intro k
  rw [v,v,q.b2,show 2=1+1 by rfl,q.flipU.double]
  exact (show ∀ a b c d : Bool,
    ((!a ^^ b) ^^ (c && d)) = !((a ^^ b) ^^ (c && d)) by decide) _ _ _ _

theorem flipW : Anti q.w 4 := by
  intro k
  rw [w,w,q.d4]
  cases q.d k <;> cases q.d 0 <;> rfl

theorem lowY (n : Nat) : q.v (n+1) = (q.v n ^^ !q.u n) := by
  induction n with
  | zero =>
    simp only [v,u,code,change,q.a1 0]
    exact (show ∀ a b c d : Bool,
      ((c ^^ (b ^^ !d)) ^^ (!(b ^^ c) && (!a ^^ a))) =
      (((b ^^ (b ^^ !d)) ^^ (!(b ^^ c) && (a ^^ a))) ^^ !(a ^^ a)) by decide) _ _ _ _
  | succ n ih =>
    rw [show n+1+1=n+2 by omega,q.flipV,q.flipU,ih]
    cases q.v n <;> cases q.u n <;> rfl

theorem lowX (n : Nat) : q.u n = decide (n%2=1) := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [q.flipU,ih,Bool.eq_iff_iff]
    simp;omega

theorem atZero : q.u 0 = false ∧ q.w 0 = false ∧ q.v 0 = !change q.z 0 := by
  simp [u,w,v,code]

theorem highY (h : q.Good) (n : Nat) (a : q.u n = false) :
    change q.z n = (if q.w n then !change q.z 0 else !q.v n) := by
  obtain ⟨r2,r4,r6⟩ := h
  obtain ⟨_,w0,v0⟩ := q.atZero
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lo : n<8
    · rw [lowX] at a
      simp at a
      rcases (show n=0 ∨ n=2 ∨ n=4 ∨ n=6 by omega) with rfl | rfl | rfl | rfl
      · simp [w0,v0]
      · rw [r2,q.flipV 0,v0,Bool.not_not]
        simp
      · rw [r4,q.flipW 0,w0];rfl
      · rw [r6,q.flipV 4,q.flipV 2,q.flipV 0,v0]
        simp
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
      have p := ih m (by omega) (by rw [lowX] at a ⊢;simp at *;omega)
      rw [q.z8.same,p,q.flipW.double m,
          show m+8=m+(2+2)+(2+2) by omega,q.flipV.double,q.flipV.double]

theorem branches (h : q.Good) (n : Nat) :
    (q.X n=0 → q.Y (n+1) = (q.Y n+3)%4) ∧
    (q.X n=2 → q.Y (n+1) =
      (if change q.z 0 then (5-q.Y n)%4 else 3-q.Y n)) := by
  have g (a : q.u n = false) :
      (q.X n=0 → q.Y (n+1) = (q.Y n+3)%4) ∧
      (q.X n=2 → q.Y (n+1) =
        (if change q.z 0 then (5-q.Y n)%4 else 3-q.Y n)) := by
    unfold X Y
    rw [q.lowY,a]
    have p := q.highY h n a
    exact (show ∀ x y z k r : Bool,
      (z ^^ k) = (if x then !r else !y) →
      (num false x=0 → num (y ^^ !false) k = (num y z+3)%4) ∧
      (num false x=2 → num (y ^^ !false) k =
        (if r then (5-num y z)%4 else 3-num y z)) by decide +kernel) _ _ _ _ _ p
  by_cases a : q.u n=false
  · exact g a
  rw [X]
  cases e : q.u n
  · contradiction
  cases q.w n <;> simp [num]

/-- Every X step is an increment or decrement, modulo four. -/
theorem direction (k : Nat) :
    q.X (k+1) = (q.X k + (if change q.w k = q.u k then 1 else 3))%4 := by
  unfold X change
  rw [q.flipU]
  exact (show ∀ a b c : Bool,
    num (!a) c = (num a b + (if (b ^^ c)=a then 1 else 3))%4 by decide) _ _ _

theorem four (a b d : Bool) :
    ∃ k < 8, q.u k = a ∧ q.v k = b ∧ q.w k = d := by
  have one : ∃ k < 2, q.u k = a := by
    by_cases eq : q.u 0 = a
    · exact ⟨0,by omega,eq⟩
    exact ⟨1,by omega,(q.flipU 0).trans
      ((show ∀ p q : Bool, p ≠ q → (!p)=q by decide) _ _ eq)⟩
  have two : ∃ k < 4, q.u k = a ∧ q.v k = b := by
    obtain ⟨k,lt,e⟩ := one
    by_cases eq : q.v k = b
    · exact ⟨k,by omega,e,eq⟩
    exact ⟨k+2,by omega,(q.flipU.double k).trans e,(q.flipV k).trans
      ((show ∀ p q : Bool, p ≠ q → (!p)=q by decide) _ _ eq)⟩
  obtain ⟨k,lt,e,f⟩ := two
  by_cases eq : q.w k = d
  · exact ⟨k,by omega,e,f,eq⟩
  exact ⟨k+4,by omega,by rw [← show k+2+2=k+4 by omega,
    q.flipU.double (k+2),q.flipU.double k,e],(q.flipV.double k).trans f,(q.flipW k).trans
      ((show ∀ p q : Bool, p ≠ q → (!p)=q by decide) _ _ eq)⟩

theorem return8 (k : Nat) :
    q.u (k+8)=q.u k ∧ q.v (k+8)=q.v k ∧ q.w (k+8)=q.w k := by
  refine ⟨?_,?_,q.flipW.double k⟩
  · rw [lowX,lowX,decide_eq_decide]
    omega
  rw [show k+8=k+(2+2)+(2+2) by omega,q.flipV.double,q.flipV.double]

theorem full (a b d z : Bool) :
    ∃ k < 16, q.u k=a ∧ q.v k=b ∧ q.w k=d ∧ q.z k=z := by
  obtain ⟨k,lt,e,f,g⟩ := q.four a b d
  by_cases eq : q.z k=z
  · exact ⟨k,by omega,e,f,g,eq⟩
  obtain ⟨s,t,u⟩ := q.return8 k
  exact ⟨k+8,by omega,s.trans e,t.trans f,u.trans g,(q.z8 k).trans
    ((show ∀ p q : Bool, p ≠ q → (!p)=q by decide) _ _ eq)⟩

theorem cycle (k : Nat) : q.X (k+16) = q.X k ∧ q.Y (k+16) = q.Y k := by
  unfold X Y
  obtain ⟨a,b,d⟩ := q.return8 k
  obtain ⟨a',b',d'⟩ := q.return8 (k+8)
  rw [show k+16=k+8+8 by omega,a',b',d',a,b,d,show k+8+8=k+(8+8) by omega,
      q.z8.double]
  simp

theorem recurring (k j : Nat) :
    q.X (k+16*j)=q.X k ∧ q.Y (k+16*j)=q.Y k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,(q.cycle _).1,(q.cycle _).2]
    exact ih

theorem borrow (h : q.Good) (z : Bool) :
    ∃ k < 16, q.X k=0 ∧ q.Y k=2*z.toNat ∧
      q.Y (k+1) = (q.Y k+3)%4 ∧ q.z (k+1) ≠ q.z k := by
  obtain ⟨k,lt,x,y,d,a⟩ := q.full false false false z
  have b : q.X k=0 := by rw [X,x,d];rfl
  have c : q.Y k=2*z.toNat := by rw [Y,y,a];simp [num]
  have p := (q.branches h k).1 b
  refine ⟨k,lt,b,c,p,?_⟩
  rw [Y,Y,y] at p
  exact (show ∀ v z u : Bool, num v u=(num false z+3)%4 → u≠z by decide) _ _ _ p

theorem compare : q.X 0=0 ∧ q.X 4=2 ∧ q.v 0=q.v 4 := by
  obtain ⟨a,b,_⟩ := q.atZero
  rw [X,X,a,b,q.flipW 0,b,lowX,q.flipV.double 0]
  simp [num]

theorem split (h : q.Good) : change q.z 0 ≠ change q.z 4 := by
  rw [h.2.1]
  simp

theorem apart {r : Nat} (hr : r=2 ∨ r=6) (n : Nat) :
    q.u (n+r)=q.u n ∧ q.v (n+r) = !q.v n ∧
    change q.w (n+r)=change q.w (n+2) := by
  refine ⟨by rw [lowX,lowX,decide_eq_decide];omega,?_,?_⟩
  · rcases hr with rfl | rfl
    · exact q.flipV n
    rw [show n+6=n+2+(2+2) by omega,q.flipV.double,q.flipV]
  rcases hr with rfl | rfl
  · rfl
  rw [show n+6=n+2+4 by omega,q.flipW.same]

/-- At the first output of X=0 change only the low bit of Y among
the first three taps. Either at this read or one read later, the new
Y changes the next X even though the old X still agrees. -/
theorem feedback :
    ∃ r, (r=2 ∨ r=6) ∧ q.w 1 = q.w (1+r) ∧
    ∃ k, (k=1 ∨ k=2) ∧ q.v k ≠ q.v (k+r) ∧
      q.X k = q.X (k+r) ∧ q.X (k+1) ≠ q.X (k+1+r) := by
  have m : ∃ r, (r=2 ∨ r=6) ∧ q.w 1=q.w (1+r) := by
    by_cases same : q.w 1=q.w 3
    · exact ⟨2,.inl rfl,same⟩
    exact ⟨6,.inr rfl,(show ∀ a b c : Bool, a≠b → c=(!b) → a=c by decide)
      _ _ _ same (q.flipW 3)⟩
  obtain ⟨r,hr,first⟩ := m
  refine ⟨r,hr,first,?_⟩
  have a (k : Nat) : q.v k ≠ q.v (k+r) := by rw [(q.apart hr k).2.1];simp
  have b (k : Nat) : q.X k = q.X (k+r) ↔ q.w k=q.w (k+r) := by
    rw [X,X,(q.apart hr k).1]
    exact (show ∀ x y z : Bool, num x y = num x z ↔ y=z by decide) _ _ _
  by_cases second : q.w 2=q.w (2+r)
  · refine ⟨2,.inr rfl,a 2,(b 2).mpr second,mt (b 3).mp ?_⟩
    intro third
    rcases hr with rfl|rfl
    · rw [third,q.flipW 1] at first
      simp at first
    rw [show 1+6=3+4 by rfl,q.flipW 3] at first
    rw [show 3+6=1+(4+4) by rfl,q.flipW.double 1] at third
    rw [third] at first
    simp at first
  exact ⟨1,.inl rfl,a 1,(b 1).mpr first,mt (b 2).mp second⟩

end Tracks
end Rule30.Ruler.Tapped
