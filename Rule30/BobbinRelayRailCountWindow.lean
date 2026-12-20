import Rule30.BobbinRelayRailProfile

/-!
Finite windows inside a vertical profile. After known scans a window
can be checked by filling backwards from its claimed result. With an
unknown arrival a four-cell synchronizing prefix may be discarded.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def Window (x : Tape) (n l : Nat) (y : Tape) := ∀ i<l,x (n+i)=y i

variable {x y z : Tape} {n l k : Nat} {t : Trace}

theorem sameCarry (h : ∀ i<l,x i=y i) (q : Carry) :
    carry q x l=carry q y l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [carry,carry,ih (fun i hi => h i (by omega)),h _ (by omega)]

theorem Window.send (h : Window x n l y) :
    Window (scan x) n l (Shadow.Control.send (state x n) y) := by
  intro i hi
  change (state x (n+i+1)).bit=_
  rw [Nat.add_assoc,along,sameCarry (x:=drop x n) (l:=i+1) (y:=y) (fun j hj => h j (by omega))]
  rfl

theorem Window.restore (e : trace x n k=t) (h : Window x n l (fillTrace t y)) :
    Window (passes x k) n l y := by
  subst t
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [trace,fillTrace] at h
    rw [show k+1=1+k by omega,passes_add x 1 k]
    apply ih (x:=scan x)
    have a := h.send
    rwa [unpack] at a

theorem Window.sweep (h : Window x n l y) (e : trace x n k=t) :
    trace x (n+l) k=walk t y l := by
  rw [step,e,cover (x:=drop x n) (y:=y) h]

theorem Window.cycle (h : Window x n l y) (e : trace x n k=t)
    (r : ∀ i : Fin l,fillTrace t z i.val=y i.val) :
    Window (passes x k) n l z :=
  Window.restore e (fun i hi => (h i hi).trans (r ⟨i,hi⟩).symm)

def trit : Fin 3 → Carry
  | 0 => cold
  | 1 => warm
  | 2 => hot

def Cuts (l : Nat) (a : Nat) (r : Carry) (b : Nat) :=
  ∀ q : Fin 3,carry (trit q) a.testBit (l+4)=r ∧
    ∀ i : Fin l,send (trit q) a.testBit (4+i.val)=b.testBit i.val

instance (l a : Nat) (r : Carry) (b : Nat) : Decidable (Cuts l a r b) := by
  unfold Cuts;infer_instance

theorem Window.shorten {a b : Nat} {r : Carry} (h : Window x n (l+4) a.testBit)
    (t : Cuts l a r b) :
    state x (n+(l+4))=r ∧ Window (scan x) (n+4) l b.testBit := by
  have digits (q : Carry) : ∃ i,trit i=q := by
    cases q
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨j,hj⟩ := digits (state x n)
  constructor
  · rw [along,sameCarry (x:=drop x n) (y:=a.testBit) h,←hj]
    exact (t j).1
  intro i hi
  rw [Nat.add_assoc,h.send _ (by omega),←hj]
  exact (t j).2 ⟨i,hi⟩

theorem Window.peel {a b : Nat} {r : Carry} (h : Window x n (l+4) a.testBit)
    (u : Cuts l a r b)
    (next : Window (scan x) (n+4) l b.testBit → trace (scan x) (n+4+l) k=t) :
    trace x (n+(l+4)) (k+1)=r::t := by
  obtain ⟨a,h⟩ := h.shorten u
  rw [trace,a,show n+(l+4)=n+4+l by omega,next h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
