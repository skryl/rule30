import Rule30.QuickLibrarySteer

/-!
A command can be specified at the tick when it reaches the marker.
Solve for the needed initial cells to its left. The unchanged exterior
on the right is part of the theorem. The periodic medium synchronizes
every preimage within 42 sites on the left.
-/
namespace Rule30.Quick.Seven.Library.Steer.Back

private def pairs (x y : Row) (r : Int) : Nat → Bool × Bool
  | 0 => (x r,x (r+1))
  | k+1 =>
    let p := pairs x y r k
    (localRule (y (r-↑k)) p.1 p.2,p.1)

def predecessor (x y : Row) (r : Int) : Row := fun i =>
  if r≤i then x i else (pairs x y r (r-i).toNat).1

variable {x y : Row} {r : Int}

private theorem pair (x y : Row) (r : Int) (n : Nat) :
    pairs x y r n=(predecessor x y r (r-↑n),predecessor x y r (r-↑n+1)) := by
  have left (k : Nat) : predecessor x y r (r-↑k)=(pairs x y r k).1 := by
    cases k with
    | zero => simp [predecessor,pairs]
    | succ k =>
      rw [predecessor,if_neg (by omega),show (r-(r-↑(k+1:Nat))).toNat=k+1 by omega]
  cases n with
  | zero => simp [predecessor,pairs,show r≤r+1 by omega]
  | succ n =>
    rw [left,show r-↑(n+1:Nat)+1=r-↑n by omega,left]
    rfl

theorem forward (h : ∀ i>r, y i=step x i) :
    step (predecessor x y r)=y := by
  funext i
  by_cases gt : r<i
  · rw [h _ gt,step,step,predecessor,predecessor,predecessor,
      if_pos (by omega),if_pos (by omega),if_pos (by omega)]
  let k := (r-i).toNat
  have at_k := pair x y r (k+1)
  rw [pairs,pair x y r k,show r-↑k=i by unfold k;omega,
    show r-↑(k+1:Nat)=i-1 by unfold k;omega] at at_k
  have solved := congrArg Prod.fst at_k
  dsimp only at solved
  rw [step,←solved]
  simp [localRule]

/-- Seeing 010 fixes the input immediately to the left of the pattern. -/
private theorem sync (x : Row) (j : Int) (a : step x (j+1)=false)
    (b : step x (j+2)=true) (c : step x (j+3)=false) : x j=true := by
  rw [step,show j+1-1=j by omega,show j+1+1=j+2 by omega] at a
  rw [step,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at b
  rw [step,show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at c
  exact (show ∀ p q r s t, localRule p q r=false → localRule q r s=true →
    localRule r s t=false → p=true by decide) _ _ _ _ _ a b c

private theorem equalLeft (h : ∀ i≤r, step x i=step y i)
    (a : x r=true) (b : y r=true) (j : Int) (le : j≤r) : x j=y j := by
  have hit : ∀ k : Nat, x (r-↑k)=y (r-↑k) ∧ x (r-↑k-1)=y (r-↑k-1) := by
    intro k
    induction k with
    | zero =>
      have e := h r (by omega)
      simp only [step,localRule,a,b,Bool.true_or] at e
      simp only [Int.natCast_zero,Int.sub_zero,a,b,true_and]
      exact (show ∀ x y : Bool, (x ^^ true)=(y ^^ true) → x=y by decide) _ _ e
    | succ k ih =>
      rw [show r-↑(k+1:Nat)=r-↑k-1 by omega]
      refine ⟨ih.2,?_⟩
      have e := h (r-↑k-1) (by omega)
      rw [step,step,ih.2,show r-↑k-1+1=r-↑k by omega,ih.1] at e
      exact (show ∀ x y p q : Bool, localRule x p q=localRule y p q → x=y by decide) _ _ _ _ e
  have v := (hit (r-j).toNat).1
  rwa [show r-↑(r-j).toNat=j by omega] at v

-- For each phase, a nearby 010 in the output background.
private def anchor (a : Nat) :=
  ((0x310518720928b3000420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08628e49669c004200108310518720928b30d38f40004200108310518720900108310518720928b30d38f41149351559761969b00108310518720928b30d38f411001083100042:Nat) >>> (6*a)) &&& 63

private theorem anchors : ∀ a : Fin 137,
    let d := anchor a.val
    d<40 ∧ base (↑a.val+↑d+1)=false ∧ base (↑a.val+↑d+2)=true ∧
    base (↑a.val+↑d+3)=false := by
  decide +kernel

theorem synchronized {s l : Int} (h : ∀ i<l, step x i=wall s i)
    (j : Int) (lt : j<l-42) : x j=wall (s-25) j := by
  let d := anchor ((j-s)%137).toNat
  have c : d<40 ∧ base (↑((j-s)%137).toNat+↑d+1)=false ∧
      base (↑((j-s)%137).toNat+↑d+2)=true ∧ base (↑((j-s)%137).toNat+↑d+3)=false :=
    anchors ⟨((j-s)%137).toNat,by omega⟩
  obtain ⟨hd,u,v,w⟩ := c
  let k := j+↑d
  have bound : k+3<l := by unfold k;omega
  have eq (m : Int) :
      base (↑((j-s)%137).toNat+↑d+m)=wall s (k+m) := by
    unfold base wall k
    congr 2
    omega
  simp only [eq] at u v w
  have e : step (wall (s-25))=wall s := by rw [step_wall,Int.sub_add_cancel]
  apply equalLeft (r:=k) _ _ _ j (by unfold k;omega)
  · intro i hi
    rw [e,h _ (by omega)]
  · apply sync x k <;> rw [h _ (by omega)] <;> assumption
  · apply sync _ k <;> rw [e] <;> assumption

/-- Preserve the earlier right half and install the later left half. -/
def repair (x : Row) : Nat → Int → Row → Row
  | 0, _, y => y
  | t+1, r, y => repair x t (r-1) (predecessor (run x t) y r)

variable {t : Nat}

/-- The rightmost possible effect travels exactly one site per tick.
No change is made to the orbit after initialization. -/
theorem restore (h : ∀ i>r, y i=run x t i) :
    run (repair x t r y) t=y ∧
    ∀ u≤t, ∀ i>r-↑t+↑u, run (repair x t r y) u i=run x u i := by
  induction t generalizing y r with
  | zero =>
    refine ⟨rfl,?_⟩
    intro u hu i hi
    rw [show u=0 by omega]
    exact h i (by omega)
  | succ t ih =>
    have hi : ∀ i>r-1, predecessor (run x t) y r i=run x t i :=
      fun i _ => if_pos (by omega)
    obtain ⟨a,b⟩ := ih hi
    have out : run (repair x (t+1) r y) (t+1)=y := by
      rw [repair,run,a]
      exact forward h
    refine ⟨out,?_⟩
    intro u hu i li
    by_cases last : u=t+1
    · rw [last,out,h _ (by omega)]
    rw [repair]
    exact b u (by omega) i (by omega)

theorem lower {s l : Int} (h : ∀ i>r, y i=run x t i)
    (bg : ∀ i<l, y i=wall s i) :
    ∀ i<l-42*↑t, repair x t r y i=wall (s-25*↑t) i := by
  induction t generalizing y r l s with
  | zero => simpa [repair]
  | succ t ih =>
    have hi : ∀ i>r-1, predecessor (run x t) y r i=run x t i :=
      fun i _ => if_pos (by omega)
    have bg' : ∀ i<l-42, predecessor (run x t) y r i=wall (s-25) i := by
      apply synchronized
      rw [forward (x:=run x t) h]
      exact bg
    intro i lt
    rw [repair,ih hi bg' i (by omega),show s-25-25*↑t=s-25*↑(t+1:Nat) by omega]

end Rule30.Quick.Seven.Library.Steer.Back
