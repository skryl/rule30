import Rule30.BobbinLogicTailBoundaryFourCut

/-! All live rounds preserve the pending-pad layout. The first two
transitions of the terminating round expose the residual digit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

def Ready (x : Cut) (n : Nat) :=
  Good x ∧ x.pc=8 ∧ view x=⟨4,rep unit n⟩
def At (x : Cut) (j n : Nat) :=
  Good x ∧ x.pc+1=Boundary.index j ∧ view x=⟨port j,rep (row j) n⟩

theorem progress {x : Cut} {n j : Nat} (p : 0<n) (l : j<9) (h : At x j n) :
    At (rotate x) (j+1) n := by
  let i : PC := ⟨j,l⟩
  obtain ⟨_,c,t⟩ := h
  rw [show Boundary.index j=i from Fin.ext (Nat.mod_eq_of_lt l)] at c
  obtain ⟨a,b,f,g⟩ := step i
  change send (port j) (row j)=⟨port j,row (j+1)⟩ at a
  change port j+delta i=port (j+1) at b
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,r,e,_⟩ := (checked g).repeat p
    rw [Good,rotate,t,batches]
    exact ⟨z,r,e⟩
  · rw [rotate,c];exact f
  · rw [rotate.view,t,c]
    simp only [turn,repeated a,b]

theorem block {x : Cut} {n : Nat} (p : 0<n) (h : Ready x (5*n)) (j : Nat) (l : j≤9) :
    At (after x j) j n := by
  induction j with
  | zero =>
    obtain ⟨g,c,t⟩ := h
    rw [rep.mul] at t
    exact ⟨g,by rw [after,c];rfl,t⟩
  | succ j ih => exact progress p (by omega) (ih (by omega))

theorem divide {x : Cut} {n : Nat} (p : 0<n) (h : Ready x (5*n)) : Ready (after x 9) n := by
  obtain ⟨g,c,t⟩ := block p h 9 (by decide)
  rw [closed] at t
  exact ⟨g,(show ∀i : PC,i+1=Boundary.index 9 → i=8 by decide) _ c,t⟩

theorem rounds {x : Cut} {n : Nat} (p : 0<n) (k : Nat)
    (h : Ready x (5^k*n)) : Ready (after x (9*k)) n := by
  induction k generalizing n with
  | zero => simpa [after] using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    rw [Nat.mul_succ,after.add]
    exact divide p (ih (by omega) h)

theorem clear {x : Cut} {j n : Nat} (p : 0<n) (l : j≤9) (h : At x j n) :
    Clear x := by
  obtain ⟨g,c,t⟩ := h
  refine ⟨g,?_⟩
  by_cases e : x.pc=1
  · right
    rw [e] at c
    have j2 := (show ∀i : Fin 10,(1 : PC)+1=Boundary.index i.val → i.val=2 by decide)
      ⟨j,by omega⟩ c
    change j=2 at j2
    rw [t,j2]
    cases n with
    | zero => contradiction
    | succ n => rfl
  · exact Or.inl e

theorem cycles {x : Cut} {n : Nat} (p : 0<n) (k : Nat)
    (h : Ready x (5^k*n)) (j : Nat) (l : j≤9*k) : Clear (after x j) := by
  induction k generalizing n j with
  | zero =>
    rw [show j=0 by omega,after]
    exact ⟨h.1,Or.inl (by rw [h.2.1];decide)⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    by_cases e : j≤9*k
    · exact ih (by omega) h _ e
    rw [show j=9*k+(j-9*k) by omega,after.add]
    exact clear p (by omega) (block p (rounds (by omega) k h) _ (by omega))

theorem last {x : Cut} {n : Nat} (p : 0<n) (h : Ready x n) :
    Clear (after x 1) := by
  obtain ⟨_,c,t⟩ := h
  refine ⟨?_,Or.inl ?_⟩
  · obtain ⟨z,r,e,_⟩ := (checked (w:=children unit) (by decide +kernel)).repeat p
    rw [Good,after,after,rotate,t,batches]
    exact ⟨z,r,e⟩
  · rw [after,after,rotate,c];exact (show (8 : PC)+1≠1 by decide)

private theorem point (p : Digit) (u : Word) (e : p≠0) :
    let x : Cell := (⟨4+p,0,1⟩,Y++u)
    Quiet x 2 ∧ read (run x 2)=true ∧ (run x 2).1.pos=1+p := by
  have stay : ∀p : Digit,table p false 0=0 := by decide
  have f : 4+p+1+1=1+p := (show ∀p : Digit,4+p+1+1=1+p by decide) _
  have g := (show ∀q : Digit,q≠0 → 1+q≠1 by decide) _ e
  dsimp only
  refine ⟨Quiet.step (by simp [read,flag,Y]) (Quiet.step
    (by simp [next,Y,read,flag]) (by intro j l;omega)),?_⟩
  simp [run,next,read,tick,flag,emit,stay,Y,f,g]

theorem probe {x : Cut} {n : Nat} (e : n%5≠0) (h : Ready x n) :
    let y := enter (after x 2)
    Quiet y 2 ∧ read (run y 2)=true ∧ (run y 2).1.pos=1+phase n := by
  obtain ⟨_,c,t⟩ := h
  have k : ∃u,(send 4 (rep unit n)).ones=1::u := by
    cases n with
    | zero => contradiction
    | succ n => rw [rep,send.append];exact ⟨_,rfl⟩
  obtain ⟨u,b⟩ := k
  have a : view (rotate x)=⟨4+phase n,1::u⟩ := by
    rw [rotate.view,c,t]
    simp only [turn,pressure,b,show delta (8+1)=0 by rfl,Fin.add_zero]
  have d : enter (after x 2)=(⟨4+phase n,0,1⟩,Y++children u) := by
    change enter (rotate (rotate x))=_
    rw [enter,rotate,a,rotate,c]
    rfl
  rw [d]
  exact point _ _ (fun v => e (congrArg Fin.val v))

def instant (x : Cut) (k : Nat) := time x (9*k+2)+2

theorem firstHit (k m : Nat) (r : m%5≠0) :
    let x := init (5^k*m)
    let t := instant x k
    Quiet (enter x) t ∧ read (run (enter x) t)=true ∧
      (run (enter x) t).1.pos=1+phase m := by
  let x := init (5^k*m)
  have p : 0<m := by omega
  have h : Ready x (5^k*m) := ⟨init.good _ (Nat.mul_pos (Nat.pow_pos (by decide)) p),rfl,initial _⟩
  have v := rounds p k h
  have z (j : Nat) (l : j<9*k+2) : Clear (after x j) := by
    by_cases a : j≤9*k
    · exact cycles p k h j a
    rw [show j=9*k+1 by omega,after.add]
    exact last p v
  obtain ⟨s,u⟩ := prepare z
  have g := probe r v
  rw [←after.add] at g
  change Quiet (enter x) (time x (9*k+2)+2) ∧ read (run (enter x) (time x (9*k+2)+2))=true ∧
    (run (enter x) (time x (9*k+2)+2)).1.pos=1+phase m
  rw [run.add,s]
  exact ⟨u.add (by rw [s];exact g.1),g.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
