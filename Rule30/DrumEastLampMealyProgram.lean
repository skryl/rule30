import Rule30.DrumEastLampMealyGuard

/-! Reserve the positive front marker for a display operation.
All other fronts have the other polarity. The input pin is adjusted
so that the written bit, and hence every live state, is unchanged. -/
namespace Rule30.DrumEast.Lamp.Branch.Mealy
open Roll (plain)
open Stream (sign)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

def tune (x : Nat × Bool) (f v : Bool) : Nat × Bool :=
  if 16≤x.1 ∧ x.1<18 then
    let g := xor f v
    (16+g.toNat,xor (xor x.2 (negative x.1)) g)
  else x

theorem tuning (x : Nat × Bool) (f v : Bool) :
    let y := tune x f v
    (showing y.1 f ↔ 16≤x.1 ∧ x.1<18 ∧ v=false) ∧
    (y.1=6 ↔ x.1=6) ∧ ∀q,step y.1 y.2 q=step x.1 x.2 q := by
  dsimp only [tune]
  split
  · rename_i h
    obtain ⟨k,d⟩ := x
    dsimp only at *
    have g : k=16 ∨ k=17 := by omega
    rcases g with rfl|rfl <;> clear h <;> cases f <;> cases v <;> cases d <;>
      refine ⟨by unfold showing;decide,by decide,fun _ => rfl⟩
  rename_i h
  unfold showing
  exact ⟨iff_of_false (fun e => h ⟨e.1,e.2.1⟩) (fun e => h ⟨e.1,e.2.1⟩),Iff.rfl,fun _ => rfl⟩

def load (p : Program) : Nat → List Nat
  | 0 => plain 225
  | i+1 =>
    let qs := load p i
    let x := tune (p i) (sign qs) (i%11!=0)
    qs++script x.1 x.2 (sign qs)

def calibrated (p : Program) : Program :=
  fun i => tune (p i) (sign (load p i)) (i%11!=0)

theorem loaded (p : Program) (i : Nat) : prior (calibrated p) i=load p i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [prior,ih,load];rfl

theorem calibratedState (p : Program) (a b : Bool) (i : Nat) :
    state (calibrated p) a b i=state p a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih]
    exact (tuning _ _ _).2.2 _

theorem calibratedShow (p : Program) (i : Nat) :
    visible (calibrated p) i ↔ 16≤(p i).1 ∧ (p i).1<18 ∧ i%11=0 := by
  rw [visible,loaded]
  exact (tuning ..).1.trans (by simp)

theorem calibratedGate (p : Program) (i : Nat) :
    (calibrated p i).1=6 ↔ (p i).1=6 := (tuning ..).2.1

theorem displayed {p : Program} (j : Nat) (d : Bool) (h : p (11*j)=(16,d)) :
    xor (calibrated p (11*j)).2 (sign (prior (calibrated p) (11*j)))=d := by
  rw [loaded,calibrated,h,show (11*j)%11=0 by omega]
  exact (show ∀d f,xor (tune (16,d) f (0!=0)).2 f=d by decide) _ _

/-- Invert the first front and parity shifts at the level of tables.
The compiled suffix sees the same problem as the nine-slot machine. -/
def adjusted (f : Transition) : Transition := fun d x y =>
  let b := xor (xor y x) d
  f d (xor x (b && d)) b

theorem inverse (d a b : Bool) (f : Transition) :
    let q := step 32 d (step 16 d (a,b))
    adjusted f d q.1 q.2=f d a b := by
  dsimp only [adjusted]
  congr 1 <;> cases d <;> cases a <;> cases b <;> rfl

def group (f : Transition) (d : Bool) (i : Nat) :=
  if i=0 then (16,d) else if i=1 then (32,d) else Double.code (adjusted f) d (i-2)

def plan (fs : Tables) (s : Nat → Bool) : Program :=
  fun i => group (fs (i/11)) (s (i/11)) (i%11)

def program (fs : Tables) (s : Nat → Bool) := calibrated (plan fs s)

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem atSlot (i : Nat) (l : i<11) : plan fs s (11*j+i)=group (fs j) (s j) i := by
  rw [plan,show (11*j+i)/11=j by omega,show (11*j+i)%11=i by omega]

theorem display : plan fs s (11*j)=(16,s j) := atSlot fs s j 0 (by decide)

theorem parity : program fs s (11*j+1)=(32,s j) := by
  rw [program,calibrated,atSlot fs s j 1 (by decide)]
  rfl

theorem literal : row (program fs s) a b tail (-23086-137940*(j:Int))=s j := by
  have h := Branch.literal (program fs s) a b tail (11*j+1) (by rw [parity];dsimp;decide)
  rw [parity] at h
  exact Eq.trans (congrArg _ (by omega)) h

theorem displayAt : visible (program fs s) j ↔ j%11=0 := by
  rw [program,calibratedShow]
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  rw [plan,group,if_pos h]
  exact ⟨by dsimp;decide,by dsimp;decide,h⟩

theorem boundary : (program fs s j).1=6 ↔ j%11=10 := by
  rw [program,calibratedGate,plan,group]
  split
  · exact iff_of_false (by dsimp;decide) (by omega)
  split
  · exact iff_of_false (by dsimp;decide) (by omega)
  rw [Double.code]
  split
  · exact iff_of_true rfl (by omega)
  exact iff_of_false (Double.coded ..).1 (by omega)

theorem afterDisplay : state (plan fs s) a b (11*j+11)=
    let q := state (plan fs s) a b (11*j)
    fs j (s j) q.1 q.2 := by
  have c (i : Nat) (h : i<9) :
      plan fs s (11*j+2+i)=Double.code (adjusted (fs j)) (s j) i := by
    rw [Nat.add_assoc,atSlot fs s j (2+i) (by omega),group,if_neg (by omega),
      if_neg (by omega),show 2+i-2=i by omega]
  rw [show 11*j+11=11*j+2+9 by omega,Double.transition c,state,state,
    display,atSlot fs s j 1 (by decide)]
  exact inverse _ _ _ _

theorem trajectory : state (program fs s) a b (11*j)=runState fs s a b j := by
  rw [program,calibratedState]
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,afterDisplay,ih,runState]

end Rule30.DrumEast.Lamp.Branch.Mealy
