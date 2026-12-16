import Rule30.HiddenTileRestartInverse

/-! A 15-tick majority relay with an unrestricted eastern exterior.
The last operand is the easternmost cell. During all fifteen ticks
the moving pair on the western boundary follows one common trace. -/
namespace Rule30.CyclicScan.Vote
open HiddenTile Ruler
set_option Elab.async false

abbrev Pins := Bool × Bool
def majority (a b e : Bool) := (a && b) || (a && e) || (b && e)
def word (p : Pins) (e : Bool) :=
  0x6013062c+2^19*p.1.toNat+2^22*p.2.toNat+2^32*e.toNat

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => tick (evolve w t)

def drive (t : Nat) := evolve (word (false,false) false) t%4

theorem pins : ∀ p : Pins, ∀ e,
    (word p e).testBit 19=p.1 ∧ (word p e).testBit 22=p.2 ∧
    (word p e).testBit 30=true ∧ (word p e).testBit 31=false ∧
    (word p e).testBit 32=e ∧
    (∀ i : Fin 32, (word p e).testBit i.val=(word p false).testBit i.val) :=
  by rintro ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem checked : ∀ p : Pins, ∀ e,
    (∀ t : Fin 15, evolve (word p e) t.val%4=drive t.val) ∧
    evolve (word p e) 15%8=1+4*(majority p.1 p.2 e).toNat := by
  rintro ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

def Ready (x : Row) (j : Int) (y : Row) (e : Bool) :=
  (∀ i<j-1, x i=y i) ∧ x (j-1)=false ∧ x j=e

def lay (j : Int) (p : Pins) (y : Row) : Row := fun i =>
  if i<j-32 then Restart.under drive (j-17) 15 y i
  else (word p false).testBit (i-(j-32)).toNat

variable {x y : Row} {j : Int} {p : Pins} {e : Bool}

theorem laid (j : Int) (p : Pins) (y : Row) : lay j p y (j-2)=true := by
  rw [lay,if_neg (by omega),show (j-2-(j-32)).toNat=30 by omega]
  exact (pins p false).2.2.1

theorem Ready.strip (h : Ready x j (lay j p y) e) : Strip x (j-32) 33 (word p e) := by
  intro i hi
  have a := pins p e
  by_cases b : i<31
  · rw [h.1 _ (by omega),lay,if_neg (by omega),
      show (j-32+↑i-(j-32)).toNat=i by omega]
    exact (a.2.2.2.2.2 ⟨i,by omega⟩).symm
  rcases show i=31 ∨ i=32 by omega with rfl|rfl
  · rw [show j-32+↑(31:Nat)=j-1 by omega,h.2.1,a.2.2.2.1]
  rw [show j-32+↑(32:Nat)=j by omega,h.2.2,a.2.2.2.2.1]

theorem Ready.read (h : Ready x j (lay j p y) e) :
    x (j-13)=p.1 ∧ x (j-10)=p.2 ∧ x j=e := by
  have q := pins p e
  rw [show j-13=j-32+↑(19:Nat) by omega,show j-10=j-32+↑(22:Nat) by omega,
    h.strip _ (by decide),h.strip _ (by decide)]
  exact ⟨q.1,q.2.1,h.2.2⟩

theorem Ready.trace (h : Ready x j (lay j p y) e) (t : Nat) :
    Strip (frame x t) (j-32) (33-2*t) (evolve (word p e) t) := by
  induction t with
  | zero => rw [origin];exact h.strip
  | succ t ih =>
    rw [show 33-2*(t+1)=33-2*t-2 by omega]
    exact ih.next

theorem Ready.step (h : Ready x j (lay j p y) e) (r : y (j-15-2)=true) :
    Ready (run x 15) (j-15) y (majority p.1 p.2 e) := by
  have w : ∀ i<j-17, run x 15 i=y i := by
    apply Restart.realized (j:=j-17) (t:=0) (d:=15) (c:=drive)
    · intro i l
      rw [run,h.1 _ (by omega),lay,if_pos (by omega)]
    intro t l
    rw [show j-17-↑(15:Nat)-↑(0:Nat)=j-32 by omega,Nat.zero_add]
    exact (h.trace t).trim (by omega) ((checked p e).1 ⟨t,l⟩)
  have f := (h.trace 15).trim (m:=3) (by decide) (q:=1+4*(majority p.1 p.2 e).toNat)
    (checked p e).2
  have q (i : Nat) (l : i<3) :
      run x 15 (j-17+↑i)=(1+4*(majority p.1 p.2 e).toNat).testBit i := by
    rw [show j-17+↑i=j-32+↑i+↑(15:Nat) by omega]
    exact f i l
  have c : ∀ b : Bool, (1+4*b.toNat).testBit 0=true ∧
      (1+4*b.toNat).testBit 1=false ∧ (1+4*b.toNat).testBit 2=b := by decide
  refine ⟨?_,?_,?_⟩
  · intro i l
    by_cases g : i<j-17
    · exact w i g
    rw [show i=j-17+↑(0:Nat) by omega,q _ (by decide),(c _).1,
      show j-17+↑(0:Nat)=j-15-2 by omega,r]
  · rw [show j-15-1=j-17+↑(1:Nat) by omega,q _ (by decide),(c _).2.1]
  rw [show j-15=j-17+↑(2:Nat) by omega,q _ (by decide),(c _).2.2]

end Rule30.CyclicScan.Vote
