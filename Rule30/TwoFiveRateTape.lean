import Rule30.TwoFiveRateLetter

/-!
The tape contains only unary copies of the independent input fields.
The last two copies survive through the whole computation and give
the initial capacities. Neither copy depends on the selected rate.
-/
namespace Rule30.Two.Feedback.Five.Rate

structure Stock where
  base : Nat
  extra : Nat
  deriving Repr, DecidableEq

def amount (b : Bool) (m e : Nat) := m + if b then e else 0

def weight (b : Bool) (n : Nat) := amount b n n

def Stock.total (w : Stock) (b : Bool) := amount b w.base w.extra

def inventory (x r : Nat) : Stock := ⟨x+r,x⟩

theorem total (x r : Nat) (b : Bool) : (inventory x r).total b=r+weight b x := by
  unfold Stock.total amount inventory weight
  cases b <;> simp [amount] <;> omega

def copies (l : Letter) : Nat → Device → Device
  | 0,f => f
  | n+1,f => (unit l).seq (copies l n f)

def record (w : Stock) :=
  copies .first w.base (copies .second w.extra (unit .push))

def ret (w : Stock) (m e : Nat) :=
  copies .both m (copies .extra e ((unit .cross).seq (record w)))

def outward (w : Stock) (n : Nat) :=
  copies .push n ((unit .cross).seq (ret w w.base w.extra))

def body (x r : Nat) := outward (inventory x r) x
def device (x y : Nat) := launch (decide (y≠0)) (body x (y-1))

theorem cost (l : Letter) (n : Nat) (f : Device) :
    (copies l n f).cost=4*n+f.cost := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,Device.cost_seq,size,ih];omega

theorem width (x y : Nat) : (device x y).turns=121+20*x+8*(y-1) := by
  rw [device,launch_width]
  unfold Device.turns body outward inventory ret record
  simp only [cost,Device.cost_seq,size]
  omega

theorem neutral (s : State) (w : Stock) : (record w).action s=s := by
  have f (l : Letter) (h : (unit l).action s=s) (n : Nat) (d : Device) :
      (copies l n d).action s=d.action s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies,Device.apply_seq,h,ih]
  rw [record,f _ (frozen s).1,f _ (frozen s).2.1,(frozen s).2.2]

theorem pay (b : Bool) (n : Nat) : weight b (n+1)=weight b n+1+b.toNat := by
  cases b <;> simp [weight,amount] <;> omega

structure Forward (v : Row) (k : Nat) (w : Stock) (n : Nat) (b : Bool) : Prop where
  base : n≤w.base
  extra : n≤w.extra
  ready : Ready v k (outward w n) (supply b)

structure Back (v : Row) (k : Nat) (w : Stock) (m e : Nat) (b p : Bool) : Prop where
  base : m≤w.base
  extra : e≤w.extra
  ready : Ready v k (ret w m e) (cue b p)

variable {v : Row} {k n m e : Nat} {w : Stock} {b p : Bool}

theorem Forward.fits (a : Forward v k w n b) : weight b n≤w.total b := by
  have i := a.base
  have j := a.extra
  cases b <;> simp [weight,amount,Stock.total] <;> omega

theorem Forward.mode (a : Forward v k w n b) : v (origin (outward w n) k+7)=b := by
  exact (a.ready.data 7 (by decide)).trans (raw b false).1

theorem Forward.test (a : Forward v k w n b) :
    run v 5 (origin (outward w n) k-1)=decide (n=0) := by
  have f := a.ready
  cases n with
  | zero =>
    rw [outward,copies] at f ⊢
    exact f.read.trans (tests b false).2.1
  | succ n =>
    rw [outward,copies] at f ⊢
    exact f.read.trans (tests b false).1

theorem Forward.next (a : Forward v k w (n+1) b) : Forward (run v 52) k w n b := by
  obtain ⟨i,j,g⟩ := a
  rw [outward,copies] at g
  have f := g.step
  rw [(cause b false).1] at f
  exact ⟨by omega,by omega,f⟩

theorem Forward.cross (a : Forward v k w 0 b) :
    Back (run v 52) k w w.base w.extra b false := by
  have f := a.ready
  rw [outward,copies] at f
  have g := f.step
  rw [(cause b false).2.1] at g
  exact ⟨Nat.le_refl _,Nat.le_refl _,g⟩

theorem Back.fits (a : Back v k w m e b p) : amount b m e≤w.total b := by
  have i := a.base
  have j := a.extra
  cases b <;> simp [amount,Stock.total] <;> omega

theorem Back.read (a : Back v k w m e b p) :
    v (origin (ret w m e) k+2)=b ∧ v (origin (ret w m e) k+7)=(b ^^ p) ∧
    run v 5 (origin (ret w m e) k-1)=decide (amount b m e=0) := by
  refine ⟨(a.ready.data 2 (by decide)).trans (raw b p).2.1,
    (a.ready.data 7 (by decide)).trans (raw b p).2.2,?_⟩
  have g := a.ready
  obtain ⟨_,_,u,j,z⟩ := tests b p
  cases m with
  | succ m =>
    rw [ret,copies] at g ⊢
    rw [g.read,u]
    simp [amount]
  | zero =>
    cases e with
    | zero =>
      rw [ret,copies,copies] at g ⊢
      rw [g.read,z]
      cases b <;> rfl
    | succ e =>
      rw [ret,copies,copies] at g ⊢
      rw [g.read,j]
      cases b <;> rfl

theorem Back.next (a : Back v k w m e b p) (h : amount b m e≠0) :
    ∃ i j, Back (run v 52) k w i j b (!p) ∧ amount b m e=amount b i j+1 := by
  obtain ⟨f,g,y⟩ := a
  cases m with
  | succ m =>
    rw [ret,copies] at y
    have u := y.step
    rw [(cause b p).2.2.1] at u
    exact ⟨m,e,⟨by omega,g,u⟩,by unfold amount;omega⟩
  | zero =>
    cases b with
    | false => contradiction
    | true =>
      cases e with
      | zero => contradiction
      | succ e =>
        rw [ret,copies,copies] at y
        have u := y.step
        rw [(cause true p).2.2.2.1,Bool.xor_true] at u
        exact ⟨0,e,⟨f,by omega,u⟩,by simp [amount]⟩

theorem done (w : Stock) (m e : Nat) (b p : Bool) (z : amount b m e=0) :
    (ret w m e).action (cue b p)=0 ↔ p=false := by
  have : m=0 := by unfold amount at z;omega
  subst m
  rw [ret,copies]
  induction e with
  | zero => rw [copies,Device.apply_seq,neutral,(cause b p).2.2.2.2]
  | succ e ih =>
    cases b with
    | false =>
      rw [copies,Device.apply_seq,(cause false p).2.2.2.1,Bool.xor_false]
      exact ih rfl
    | true => simp [amount] at z

end Rule30.Two.Feedback.Five.Rate
