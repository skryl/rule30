import Rule30.GridRevisitMajorityHigherTriple

/-!
Direct tests on the west-moving pair. The receiver consumes its newly
computed state on the following tick. Replacing a single intermediate
state bit can reverse the selected arithmetic output. Replacing both by
the unbroken state has a distinct, exactly characterized effect.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false
set_option maxHeartbeats 1000000

def failed (x : Row) (p : Int) :=
  (step x (p-1),step x p)≠(false,!(x p || x (p+1)))

def atPair (x : Row) (p : Int) (u : Nat) :=
  failed (run x (u+1)) (p-↑u+1)

def pair (x : Row) (p : Int) (l r : Bool) : Row := fun i =>
  if i=p then l else if i=p+1 then r else x i

def receive (x : Row) (p : Int) (a : Bool) := step x (if a then p-1 else p)

def mask (a v l r : Bool) := if a then v || l else l || r

variable {x : Row} {p : Int} {j t : Nat} {a c h d e : Bool}

theorem Track.regular (g : Track x p j true h d e) (l : t<j/2) :
    ¬atPair x p t := by
  have f : Track x p (j-2*t+2*t) true h d e := by
    rw [Nat.sub_add_cancel (by omega)];exact g
  have r := f.advance
  rw [show j-2*t=(j-2*t-2)+2 by omega] at r
  have z := r.reduce
  rw [atPair,failed,run,show p-↑t+1-1=p-↑t by omega]
  have eq : step (run x t) (p-↑t)=true := by
    simpa only [Int.sub_add_cancel] using z.side
  intro neq
  apply neq
  have a (y : Row) (i : Int) (b : y (i-1)=true) (c : y i=true) :
      (step y i,step y (i+1))=(false,!(y (i+1) || y (i+1+1))) := by
    rw [step,step,show i+1-1=i by omega,b,c];simp [localRule]
  exact a _ _ z.lead eq

theorem Result.detect (g : Result x p a c h d e) :
    failed (step x) (p+1) ↔ h=true ∨ (a=false ∧ d=true) := by
  obtain ⟨f,k,l,r,_⟩ := g
  rw [failed,show p+1-1=p by omega,show p+1+1=p+2 by omega,f,k,l,r]
  exact (by decide : ∀a c h d : Bool,
    (left a c h d,right a c h)≠(false,!(false || c)) ↔ h=true ∨ (a=false ∧ d=true)) _ _ _ _

theorem Track.detect (g : Track x p j true h d e) :
    atPair x p (j/2) ↔ h=true ∨ (odd j=false ∧ d=true) := g.compute.detect

theorem Track.firstFailure (g : Track x p j true true d e) :
    (∀t<j/2,¬atPair x p t) ∧ atPair x p (j/2) :=
  ⟨fun _ l => g.regular l,g.detect.mpr (.inl rfl)⟩

theorem inspect (x : Row) (p : Int) (a : Bool) :
    receive x p a =
      ((if a then x (p-2) else x (p-1)) ^^ mask a (x (p-1)) (x p) (x (p+1))) := by
  cases a <;> simp [receive,mask,step,localRule,show p-1-1=p-2 by omega]

theorem Result.write (g : Result x p a c h d e) (l r : Bool) :
    let z := step (step x)
    let v := nextBit a c h d e
    receive (pair z p l r) p a =
      (e ^^ op a c h d ^^ mask a v (left a c h d) (right a c h) ^^ mask a v l r) := by
  obtain ⟨_,_,f,k,w,o⟩ := g
  change receive (step (step x)) p a=_ at o
  rw [inspect,f,k,w] at o
  dsimp only
  have u (z : Row) : pair z p l r (p-1)=z (p-1) ∧ pair z p l r (p-2)=z (p-2) ∧
      pair z p l r p=l ∧ pair z p l r (p+1)=r := by
    simp only [pair,if_neg (by omega : p-1≠p),if_neg (by omega : p-1≠p+1),
      if_neg (by omega : p-2≠p),if_neg (by omega : p-2≠p+1),if_pos rfl,
      if_neg (by omega : p+1≠p)]
    simp
  obtain ⟨m,n,q,s⟩ := u (step (step x))
  rw [inspect,m,n,q,s,w,←o]
  simp [Bool.xor_assoc]

/-- A replacement by the normal pair may be masked by the following operand. -/
theorem Result.repair (g : Result x p a c true d e) :
    let z := step (step x)
    receive (pair z p false (!c)) p a ≠ receive z p a ↔
      (if a then d=c else d=true ∨ c=true) := by
  have o : receive (step (step x)) p a=(e ^^ op a c true d) := g.2.2.2.2.2
  dsimp only
  rw [g.write,o]
  clear g o
  revert a c d e
  decide +kernel

/-- Flipping the western bit of the actual intermediate pair has a
separate criterion, including cases where repairing both bits cancels. -/
theorem Result.flip (g : Result x p a c true d e) :
    let z := step (step x)
    receive (pair z p (!z p) (z (p+1))) p a ≠ receive z p a ↔
      (if a then d=c else c=false) := by
  have o : receive (step (step x)) p a=(e ^^ op a c true d) := g.2.2.2.2.2
  dsimp only
  rw [g.write,o,g.2.2.1,g.2.2.2.1]
  clear g o
  revert a c d e
  decide +kernel

theorem Track.operation (g : Track x p j true h d e) :
    let z := run x (j/2+2)
    let q := p-↑(j/2:Nat)
    let a := odd j
    let c := odd (j/2)
    z q=left a c h d ∧ z (q+1)=right a c h ∧
    receive z q a=(e ^^ op a c h d) :=
  ⟨g.compute.2.2.1,g.compute.2.2.2.1,g.compute.2.2.2.2.2⟩

end Rule30.Grid.Revisit.Majority.Higher.Triple
