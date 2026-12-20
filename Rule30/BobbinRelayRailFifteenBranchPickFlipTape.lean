import Rule30.BobbinRelayRailFifteenBranchPickFlipTable

/-!
A single linear tape of 36-way orders. The program is independent
of the input bit. The stock is restored after every legal step.
The starting position and initial count are unrestricted.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev Program := Nat → Table
abbrev Store := Bool × Nat

def amount (t : Table) (v : Store) := v.2+(t v.1).2.val
def next (t : Table) (v : Store) : Store := ((t v.1).1,amount t v-1)
def state (f : Program) (v : Store) : Nat → Store
  | 0 => v
  | j+1 => next (f j) (state f v j)

def valid (f : Program) (v : Store) (m : Nat) :=
  ∀ j<m,0<amount (f j) (state f v j)

def book (f : Program) : Tape := fun k => record (f (k/4585)) (k%4585)
def cut (n j : Nat) := n+4585*j

def Future (x : Tape) (n : Nat) (f : Program) (j : Nat) :=
  ∀ k≥j,Window x (cut n k) 4585 (record (f k))

structure Running (x : Tape) (n : Nat) (f : Program) (v : Store) (j : Nat) : Prop where
  current : At x (cut n j) (line (state f v j).1 (state f v j).2)
  program : Future x n f j

variable {f : Program} {v : Store} {x : Tape} {n i j : Nat} {b : Bool}

theorem position (n j : Nat) : cut n (j+1)=cut n j+4585 := by unfold cut;omega

theorem initial (h : At x n (line v.1 v.2)) (t : drop x n=book f) :
    Running x n f v 0 := by
  refine ⟨h,?_⟩
  intro k _ r hr
  rw [cut,Nat.add_assoc,show x (n+(4585*k+r))=_ from congrFun t (4585*k+r),
    book,show (4585*k+r)/4585=k by omega,show (4585*k+r)%4585=r by omega]

theorem Future.again (s : Future x n f j) (h : At x (cut n j) (line b i))
    (l : 31≤i) : Future (passes x 465) n f j := by
  intro k hk
  have r : ∃ a m,31≤m ∧ At x (cut n k) (line a m) := by
    induction hk with
    | refl => exact ⟨b,i,l,h⟩
    | @step k hk ih =>
      obtain ⟨a,m,l,w⟩ := ih
      have e := grow w (s k hk)
      rw [←position] at e
      exact ⟨_,_,by omega,e⟩
  obtain ⟨a,m,hm,w⟩ := r
  exact preserve (j:=31) w (s k hk) hm

theorem Running.advance (r : Running x n f v j)
    (l : 0<amount (f j) (state f v j)) :
    Running (passes x 465) n f v (j+1) := by
  have w := r.program j (Nat.le_refl _)
  constructor
  · rw [position,state]
    exact update r.current w l
  have s : Future x n f (j+1) := fun k g => r.program k (by omega)
  have y := grow r.current w
  rw [←position] at y
  exact s.again y (by unfold amount at l;omega)

theorem runProgram (h : At x n (line v.1 v.2)) (e : drop x n=book f)
    (ok : valid f v j) : Running (passes x (465*j)) n f v j := by
  induction j with
  | zero => exact initial h e
  | succ j ih =>
    rw [show 465*(j+1)=465*j+465 by omega,passes_add]
    exact (ih (fun k hk => ok k (by omega))).advance (ok j (by omega))

theorem bound (f : Program) (v : Store) (j : Nat) : (state f v j).2≤v.2+j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have c := ((f j (state f v j).1).2).isLt
    rw [state,next]
    dsimp only [amount]
    omega

theorem exterior {k : Nat} (cycle : ∀ t≥j,f (t+k)=f t) :
    Repeats (book f) (4585*j) (4585*k) := by
  intro i hi
  rw [book,book,show (i+4585*k)/4585=i/4585+k by omega,cycle _ (by omega),
    show (i+4585*k)%4585=i%4585 by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
