import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceSelect

/-!
Three selector records remove the last data-dependent padding.
Any number of further selectors reads the retained zero bit. The front
keeps the full modified count on every return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def copies (k : Nat) (s : Tape) := Stage.copies 1687 Twin.selector k s
def material := Stage.periodic 1687 Twin.selector
def stock (m : Nat) (s : Tape) := layout (copies (3+m) s)
def cut (n m : Nat) := n+7011+1687*m
def forward (B m : Nat) := B+320+76*m
def behind (m : Nat) := 58+11*m
def update (j m : Nat) := j+(j==0).toNat*m

structure Retained (x : Tape) (n i j : Nat) (b : Bool) : Prop where
  front : Ahead x n i
  rear : At x n (Flip.line b j)

variable {x s : Tape} {n i j B m k : Nat} {b a : Bool}

theorem strip (h : At x n (Flip.line b j)) : At x n (Short.line j) := by
  rw [Flip.common] at h
  exact (At.take h).1

theorem applyOne (l : 2≤n) (g : 0<j) (h : Retained x n i j b)
    (w : Window x n 1687 Twin.selector) :
    Retained x (n+1687) (i+76) (j+(11+b.toNat)) b := by
  have u : At x n pulse := by
    cases j
    · omega
    exact (Flip.extra h.rear).1
  rw [←Nat.add_assoc]
  exact ⟨Twin.FrontSelect.active l u h.front w,Choice.chosen h.rear w⟩

theorem travel (l : 2≤n) (g : 0<j) (h : Retained x n i j b) (d : drop x n=copies k s) :
    Retained x (n+1687*k) (i+76*k) (j+(11+b.toNat)*k) b ∧ drop x (n+1687*k)=s := by
  induction k generalizing n i j with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    rw [copies,Stage.copies] at d
    obtain ⟨w,t⟩ := Stage.unpack d
    have z := ih (by omega) (by omega) (applyOne l g h w) t
    rw [Nat.mul_succ 1687,Nat.mul_succ 76,Nat.mul_succ (11+b.toNat)]
    rw [show n+(1687*k+1687)=n+1687+1687*k by omega,
      show i+(76*k+76)=i+76+76*k by omega,
      show j+((11+b.toNat)*k+(11+b.toNat))=j+(11+b.toNat)+(11+b.toNat)*k by omega]
    exact z

theorem staged (p : Reread.Ready x n (B+i) j a (stock m s)) :
    Retained (steps x 28) (cut n m) (B+319+credit i j+76*m)
      (behind m+update j m) (j==0) ∧ drop (steps x 28) (cut n m)=s := by
  obtain ⟨h,d⟩ := transfer p
  have v : Retained (steps x 28) (n+1950) (B+91+credit i j) (22+j+3*Rear.cost j) (j==0) :=
    ⟨AndWave.exactFront h.forward,by rw [←Choice.bitTrain];exact h.backward⟩
  have z := travel (k:=3+m) (by omega) (by omega) v d
  rw [show n+1950+1687*(3+m)=cut n m by unfold cut;omega,
    show B+91+credit i j+76*(3+m)=B+319+credit i j+76*m by omega,
    show 22+j+3*Rear.cost j+(11+(j==0).toNat)*(3+m)=behind m+update j m by
      cases j <;> simp [behind,update,Rear.cost] <;> omega] at z
  exact z

theorem result (p : Reread.Ready x n (B+i) j a (stock m s)) (l : Rear.cost j≤i) :
    Retained (steps x 28) (cut n m) (forward B m+(i-Rear.cost j))
      (behind m+update j m) (j==0) ∧ drop (steps x 28) (cut n m)=s := by
  rw [show forward B m+(i-Rear.cost j)=B+319+credit i j+76*m by
    cases j <;> simp [forward,credit,Rear.cost] at l ⊢ <;> omega]
  exact staged p

theorem debit (l : Rear.cost j*m≤j) :
    behind m+update j m=58+12*m+(j-Rear.cost j*m) := by
  cases j <;> simp [behind,update,Rear.cost] at l ⊢ <;> omega

theorem subtractBoth (p : Reread.Ready x n (B+i) j a (stock 1 s)) (l : Rear.cost j≤i) :
    Retained (steps x 28) (cut n 1) (B+396+(i-Rear.cost j))
      (70+(j-Rear.cost j)) (j==0) ∧ drop (steps x 28) (cut n 1)=s := by
  have h := result p l
  rw [debit (by cases j <;> simp [Rear.cost])] at h
  simp only [Nat.mul_one] at h
  exact h

theorem continuous (p : Reread.Ready x n (B+i) j a (layout material)) (l : Rear.cost j≤i)
    (m : Nat) :
    Retained (steps x 28) (cut n m) (forward B m+(i-Rear.cost j))
      (behind m+update j m) (j==0) ∧ drop (steps x 28) (cut n m)=material := by
  refine result (a:=a) ?_ l
  rw [stock,copies,material,Stage.fixed]
  exact p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
