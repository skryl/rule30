import Rule30.FrontGuard

/-!
Two independent raw bits meet after a blank run of any multiple of
eight cells. The first bit is retained on a moving ray. The second
travels west. They have a common two-ray output clock up to their
collision. There are no conditions on either exterior.
-/
namespace Rule30.ForwardLoom.Latch
open Ruler (frame)
open Rotor.Front (Fits E E_bit)

def socket (a : Bool) : Nat := if a then 54 else 22
def pulse (b : Bool) : Nat := if b then 11 else 3
def far (r : Int) (n : Nat) := r+7+8*↑n
def time (n : Nat) := 4*n+4
def result (a b : Bool) := a && !b

/-- Positions increase eastward. The first bit of the packet is its
westward 1 front. The literal bit three places behind it is the data. -/
structure Ready (x : Row) (r : Int) (n : Nat) (a b : Bool) : Prop where
  low : Fits x (r+1) 6 (socket a)
  gap : ∀ i, r+7≤i → i<far r n → x i=false
  high : Fits x (far r n) 4 (pulse b)

variable {x : Row} {r : Int} {n t : Nat} {a b : Bool}

theorem Ready.bits (h : Ready x r n a b) :
    x (r+6)=a ∧ x (far r n+3)=b := by
  rw [show r+6=r+1+↑(5:Nat) by omega, h.low 5 (by decide),
    show far r n+3=far r n+↑(3:Nat) by omega,h.high 3 (by decide)]
  cases a <;> cases b <;> decide

private def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => E (evolve w t)

private theorem compute {m w : Nat} (h : Fits x r m w) (t i : Nat) (e : i+2*t<m) :
    frame x t (r+↑i)=(evolve w t).testBit i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,evolve,h _ (by omega)]
  | succ t ih =>
    rw [Ruler.add,Rotor.tick,evolve,E_bit,show r+↑i+1=r+↑(i+1:Nat) by omega,
      show r+↑i+2=r+↑(i+2:Nat) by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem reserve (h : Ready x r (n+1) a b) : Fits x (r+1) 14 (socket a) := by
  intro i hi
  by_cases u : i<6
  · exact h.low i u
  rw [h.gap _ (by omega) (by unfold far;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show socket a<2^6 by
    cases a <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem buffer (h : Ready x r (n+1) a b) :
    Fits x (far r n) 12 (pulse b <<< 8) := by
  have z : Fits x (far r n) 8 0 := by
    intro i hi
    rw [h.gap _ (by unfold far;omega) (by unfold far;omega)]
    simp
  have q := h.high
  rw [show far r (n+1)=far r n+↑(8:Nat) by unfold far;omega] at q
  simpa using z.join q (by decide)

/-- The receiver is back in its original state four ticks later.
Only the length of blank space has changed. -/
theorem Ready.next (h : Ready x r (n+1) a b) : Ready (frame x 4) r n a b := by
  constructor
  · intro i hi
    rw [compute (reserve h) 4 i (by omega)]
    exact (show ∀ v : Bool, ∀ k : Fin 6,
      (evolve (socket v) 4).testBit k.val=(socket v).testBit k.val by
      decide +kernel) a ⟨i,hi⟩
  · intro i lo hi
    have z : Fits x i 9 0 := by
      intro k hk
      rw [h.gap _ (by omega) (by unfold far at *;omega)]
      simp
    have q := compute z 4 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at q
    exact q
  · intro i hi
    rw [compute (buffer h) 4 i (by omega)]
    exact (show ∀ v : Bool, ∀ k : Fin 4,
      (evolve (pulse v <<< 8) 4).testBit k.val=(pulse v).testBit k.val by
      decide +kernel) b ⟨i,hi⟩

/-- All intermediate positions of the two literal inputs on one orbit. -/
theorem Ready.flight (h : Ready x r n a b) (k : Nat) (e : k≤n) :
    Ready (frame x (4*k)) r (n-k) a b := by
  induction k with
  | zero => simpa [Ruler.origin] using h
  | succ k ih =>
    have z := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at z
    rw [Nat.mul_succ,Ruler.add]
    exact z.next

private def combined (a b z : Bool) :=
  (socket a ||| (pulse b <<< 6)) ||| (z.toNat <<< 10)

private theorem joined (h : Ready x r 0 a b) :
    Fits x (r+1) 11 (combined a b (x (r+11))) := by
  have u := h.high
  rw [show far r 0=r+1+↑(6:Nat) by unfold far;omega] at u
  have w : Fits x (r+1+↑(10:Nat)) 1 (x (r+11)).toNat := by
    intro i hi
    rw [show i=0 by omega,show r+1+↑(10:Nat)+↑(0:Nat)=r+11 by omega]
    cases x (r+11) <;> decide
  exact (h.low.join u (by cases a <;> decide)).join w (by cases a <;> cases b <;> decide)

def clock (t i : Nat) := (evolve 22 (t%4)).testBit i

private theorem first (h : Ready x r n a b) (u i : Nat) (hu : u<4) (hi : i<2) :
    frame x u (r+1+↑i)=clock u i := by
  cases n with
  | zero =>
    rw [compute (joined h) u i (by omega)]
    exact (show ∀ p q z : Bool, ∀ s : Fin 4, ∀ k : Fin 2,
      (evolve (combined p q z) s.val).testBit k.val=clock s.val k.val by
      decide +kernel) a b _ ⟨u,hu⟩ ⟨i,hi⟩
  | succ n =>
    rw [compute (reserve h) u i (by omega)]
    exact (show ∀ p : Bool, ∀ s : Fin 4, ∀ k : Fin 2,
      (evolve (socket p) s.val).testBit k.val=clock s.val k.val by
      decide +kernel) a ⟨u,hu⟩ ⟨i,hi⟩

theorem Ready.before (h : Ready x r n a b) (u i : Nat) (hu : u<time n) (hi : i<2) :
    frame x u (r+1+↑i)=clock u i := by
  have f := h.flight (u/4) (by unfold time at hu;omega)
  have q := first f (u%4) i (by omega) hi
  rw [← Ruler.add,show 4*(u/4)+u%4=u by omega,clock,Nat.mod_mod] at q
  exact q

theorem Ready.meet (h : Ready x r n a b) :
    frame x (time n) (r+1)=false ∧ frame x (time n) (r+2)=(!result a b) ∧
    frame x (time n) (r+3)=true := by
  have f := h.flight n (Nat.le_refl _)
  rw [Nat.sub_self] at f
  have w := joined f
  rw [time,Ruler.add,show r+2=r+1+↑(1:Nat) by omega,show r+3=r+1+↑(2:Nat) by omega]
  have g := compute w 4 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at g
  rw [g,compute w 4 1 (by decide), compute w 4 2 (by decide)]
  exact (show ∀ p q z : Bool,
    (evolve (combined p q z) 4).testBit 0=false ∧
    (evolve (combined p q z) 4).testBit 1=(!result p q) ∧
    (evolve (combined p q z) 4).testBit 2=true by decide +kernel) a b _

end Rule30.ForwardLoom.Latch
