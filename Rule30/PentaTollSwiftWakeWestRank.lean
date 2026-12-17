import Rule30.PentaTollSwiftWakeWest

/-!
The westbound transfer can be tested at a common western operand.
Suppose this failed. Since both source values are available, the
operand on every open gate would be either a copy of the source or
its complement. Absorb that fixed sign into the operand. At any time
compare the two phases separated by d. The three allowed (w,z) values
for y=0 and the three for y=1 give nine states. Their rank can only
increase. At a stable rank either the source never changes again or
the operand alternates every tick but changes at even delay d.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

private def grade (a b c e : Bool) : Nat :=
  if b then
    if a then (if e then (if c then 1 else 0) else 4)
    else (if e then (if c then 1 else 4) else 0)
  else if c && e then 2 else 3

private def rank (a b y c e : Bool) : Nat :=
  if y then grade c e a b else grade a b c e

private theorem ranked :
    ∀ a b y c e g h : Bool,
      let u := a ^^ (b || y)
      let v := b ^^ (y || g)
      let r := y ^^ (g || h)
      let s := c ^^ (e || !y)
      let l := e ^^ ((!y) || g)
      (b=false → a=y) → (e=false → c=(!y)) →
      (v=false → u=r) → (l=false → s=(!r)) →
        rank a b y c e≤rank u v r s l ∧
        (rank a b y c e=rank u v r s l →
          (rank a b y c e=0 → u=(!a) ∧ c≠a) ∧
          (rank a b y c e≠0 → g=false)) := by decide +kernel

private theorem steady (r : Nat → Nat) (step : ∀ t,r t≤r (t+1))
    (n : Nat) (bound : ∀ t,r t≤n) :
    ∃ s,∀ t,s≤t → r t=r s := by
  induction n with
  | zero => exact ⟨0,fun t _ => by have := bound t;have := bound 0;omega⟩
  | succ n ih =>
    by_cases full : ∃ s,r s=n+1
    · obtain ⟨s,h⟩ := full
      refine ⟨s,fun t e => ?_⟩
      induction e with
      | refl => rfl
      | @step k e v => change r (k+1)=r s;have := step k;have := bound (k+1);omega
    exact ih (fun t => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (bound t)
      (fun h => full ⟨t,h⟩)))

variable {d : Nat} {f : Nat → Lane}

private theorem independent (p : Walk f d) (copy : ∀ t,(f t).z=false → (f t).w=(f t).y) :
    False := by
  let r (t : Nat) := rank (f t).w (f t).z (f t).y (f (t+d)).w (f (t+d)).z
  have progress (t : Nat) :
      r t≤r (t+1) ∧ (r t=r (t+1) →
        (r t=0 → (f (t+1)).w=(!(f t).w) ∧ (f (t+d)).w≠(f t).w) ∧
        (r t≠0 → (f t).g=false)) := by
    have v := copy (t+d)
    rw [p.flip] at v
    have s := copy (t+1)
    rw [p.left,p.near,p.center] at s
    have l := copy (t+d+1)
    rw [p.left,p.near,p.flip,p.right,show t+d+1=t+1+d by omega,p.flip,p.center] at l
    unfold r
    rw [show t+1+d=t+d+1 by omega,p.left,p.left,p.near,p.near,p.center,p.flip,p.right]
    exact ranked _ _ _ _ _ _ _ (copy t) v s l
  obtain ⟨s,b⟩ := steady r (fun t => (progress t).1) 4 (fun _ =>
    (show ∀ a b c e g : Bool,rank a b c e g≤4 by decide) _ _ _ _ _)
  have stable (t : Nat) (e : s≤t) :=
    (progress t).2 ((b t e).trans (b (t+1) (by omega)).symm)
  by_cases a : r s=0
  · have w := evenRun (a:=fun t => (f t).w) (s:=s)
      (fun t h => ((stable t h).1 ((b _ h).trans a)).1) p.even
    exact ((stable s (by omega)).1 a).2 w
  have silent (t : Nat) (e : s≤t) : (f t).g=false :=
    (stable t e).2 (fun u => a ((b t e).symm.trans u))
  have constant (k : Nat) : (f (s+k)).y=(f s).y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have q := silent (s+k) (by omega)
      have j : (f (s+k)).h=false := by
        cases e : (f (s+k)).h
        · rfl
        have z := p.side (s+k) q e
        rw [silent _ (by omega)] at z
        contradiction
      rw [←Nat.add_assoc,p.center,q,j,ih]
      simp
  have v := constant d
  rw [p.flip] at v
  cases e : (f s).y <;> rw [e] at v <;> contradiction

private def signed (f : Nat → Lane) (a : Bool) (t : Nat) :=
  {f t with w:=(f t).w ^^ a}

private theorem shift (p : Walk f d) (a : Bool) : Walk (signed f a) d := by
  refine ⟨p.even,p.flip,p.right,p.far,?_,p.near,p.center,p.side⟩
  intro t
  dsimp only [signed]
  rw [p.left]
  exact (show ∀ b c d : Bool,((b ^^ c) ^^ d)=((b ^^ d) ^^ c) by decide) _ _ _

theorem Walk.branch (p : Walk f d) :
    ∃ a : Bool,∀ y : Bool,∃ t,(f t).w=a ∧ (f t).z=false ∧ (f t).y=y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,z,q⟩ := p.low
  obtain ⟨u,v,h⟩ := p.high
  have sep (i j : Nat) (A : (f i).z=false) (B : (f i).y=false)
      (C : (f j).z=false) (D : (f j).y=true) : (f i).w≠(f j).w := by
    intro e
    apply no
    refine ⟨(f i).w,fun y => ?_⟩
    cases y
    · exact ⟨i,rfl,A,B⟩
    exact ⟨j,e.symm,C,D⟩
  apply independent (shift p (f s).w)
  intro t k
  dsimp only [signed] at k ⊢
  cases e : (f t).y
  · exact (show ∀ a b c : Bool,a≠c → b≠c → (a ^^ b)=false by decide)
      _ _ _ (sep _ _ k e v h) (sep _ _ z q v h)
  exact (show ∀ a b : Bool,b≠a → (a ^^ b)=true by decide) _ _ (sep _ _ z q k e)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
