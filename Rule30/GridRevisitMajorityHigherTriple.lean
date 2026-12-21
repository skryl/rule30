import Rule30.Basic

/-!
The first nonzero ray enters a pair that alternates 00 and 01.
Track three consecutive memory cells h, d, e. One ordinary tick
after the interrupted transition the pair computes a Boolean function
of the tracked cells, with the operation selected by the distance mod 4.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false
set_option maxHeartbeats 1000000

def odd (j : Nat) := decide (j%2=1)

/-- The two leading cells face a pair whose OR is b. -/
structure Track (x : Row) (p : Int) (j : Nat) (b h d e : Bool) : Prop where
  lead : x p=true
  side : x (p+1)=true
  phase : (x (p+2) || x (p+3))=b
  clear : ∀k<j,x (p-1-↑k)=false
  first : x (p-1-↑j)=h
  second : x (p-2-↑j)=d
  third : x (p-3-↑j)=e

variable {x : Row} {p : Int} {j k m : Nat} {b h d e : Bool}

theorem Track.reduce (r : Track x p (j+2) b h d e) :
    Track (step x) (p-1) j (!b) h (d ^^ h) (e ^^ (d || h)) := by
  have u : x (p-1)=false := by simpa using r.clear 0 (by omega)
  have v : x (p-1-1)=false := by simpa using r.clear 1 (by omega)
  have a : x (p-1-↑(j+2:Nat)+1)=false := by
    rw [show p-1-↑(j+2:Nat)+1=p-1-↑(j+1:Nat) by omega,r.clear _ (by omega)]
  have c : x (p-1-↑(j+2:Nat)+2)=false := by
    rw [show p-1-↑(j+2:Nat)+2=p-1-↑j by omega,r.clear _ (by omega)]
  constructor
  · rw [step,v,show p-1+1=p by omega,r.lead,u]
    rfl
  · rw [show p-1+1=p by omega,step,r.lead,u]
    rfl
  · rw [show p-1+2=p+1 by omega,show p-1+3=p+2 by omega,
      step,step,show p+1-1=p by omega,show p+1+1=p+2 by omega,
      show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,
      localRule,localRule,r.lead,r.side,r.phase]
    simp
  · intro i hi
    rw [step,show p-1-1-↑i-1=p-1-↑(i+2:Nat) by omega,
      show p-1-1-↑i+1=p-1-↑i by omega,show p-1-1-↑i=p-1-↑(i+1:Nat) by omega,
      r.clear _ (by omega),r.clear _ (by omega),r.clear _ (by omega)]
    rfl
  · rw [step,show p-1-1-↑j-1=p-1-↑(j+2:Nat) by omega,
      show p-1-1-↑j+1=p-1-↑(j+2:Nat)+2 by omega,
      show p-1-1-↑j=p-1-↑(j+2:Nat)+1 by omega,r.first,a,c]
    simp [localRule]
  · rw [step,show p-1-2-↑j-1=p-2-↑(j+2:Nat) by omega,
      show p-1-2-↑j+1=p-1-↑(j+2:Nat)+1 by omega,
      show p-1-2-↑j=p-1-↑(j+2:Nat) by omega,r.second,r.first,a]
    simp [localRule]
  rw [step,show p-1-3-↑j-1=p-3-↑(j+2:Nat) by omega,
    show p-1-3-↑j+1=p-1-↑(j+2:Nat) by omega,
    show p-1-3-↑j=p-2-↑(j+2:Nat) by omega,r.third,r.second,r.first]
  rfl

theorem toggle (m : Nat) : odd (m+1)=(!odd m) := by
  by_cases g : m%2=1
  · simp [odd,g,show (m+1)%2=0 by omega]
  simp [odd,g,show (m+1)%2=1 by omega]

theorem Track.advance (r : Track x p (k+2*m) b h d e) :
    Track (run x m) (p-↑m) k (b ^^ odd m) h
      (d ^^ (h && odd m)) (e ^^ ((d || h) && odd m)) := by
  induction m generalizing k with
  | zero => simpa [run,odd] using r
  | succ m ih =>
    rw [show k+2*(m+1)=k+2+2*m by omega] at r
    have q := (ih r).reduce
    have s : ∀b h d e u : Bool,
        (!(b ^^ u))=(b ^^ !u) ∧
        (d ^^ (h && u) ^^ h)=(d ^^ (h && !u)) ∧
        (e ^^ ((d || h) && u) ^^ ((d ^^ (h && u)) || h))=(e ^^ ((d || h) && !u)) := by
      decide
    obtain ⟨a,c,g⟩ := s b h d e (odd m)
    rw [run,show p-↑(m+1:Nat)=p-↑m-1 by omega,toggle,←a,←c,←g]
    exact q

/-- The position within the first pair is a, the incoming phase is c. -/
def left (a c h d : Bool) := if a then h else d ^^ (h && !c)
def right (a c h : Bool) := if a then !c else (!h) ^^ c
def nextBit (a c h d e : Bool) :=
  if a then !(d ^^ (h && !c))
  else e ^^ (if c then (!h || d) else !(h ^^ d))
def op (a c h d : Bool) :=
  if a then (if c then h ^^ d else h && !d)
  else (if c then !d else h || d)

/-- The selected output is the western cell for odd j and eastern for even j. -/
def Result (x : Row) (p : Int) (a c h d e : Bool) :=
  let y := step x
  let z := step y
  y (p+1)=false ∧ y (p+2)=c ∧
  z p=left a c h d ∧ z (p+1)=right a c h ∧ z (p-1)=nextBit a c h d e ∧
  step z (if a then p-1 else p)=(e ^^ op a c h d)

private theorem short (r : Track x p k (!b) h
    (d ^^ (h && b)) (e ^^ ((d || h) && b))) (l : k<2) :
    Result x p (odd k) b h d e := by
  have initial : step x (p+1)=false ∧ step x (p+2)=b := by
    rw [step,step,show p+1-1=p by omega,show p+1+1=p+2 by omega,
      show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,localRule,localRule,
      r.lead,r.side,r.phase]
    simp
  have v : step x p=(!x (p-1)) := by rw [step,r.lead];simp [localRule]
  have w : step x (p-1)=(!x (p-2)) := by
    rw [step,show p-1-1=p-2 by omega,show p-1+1=p by omega,r.lead];simp [localRule]
  have f : step x (p-2)=localRule (x (p-3)) (x (p-2)) (x (p-1)) := by
    rw [step,show p-2-1=p-3 by omega,show p-2+1=p-1 by omega]
  have g : step x (p-3)=localRule (x (p-4)) (x (p-3)) (x (p-2)) := by
    rw [step,show p-3-1=p-4 by omega,show p-3+1=p-2 by omega]
  have atStep (y : Row) (i : Int) : step y i=localRule (y (i-1)) (y i) (y (i+1)) := rfl
  have z : step (step x) p=localRule (!x (p-2)) (!x (p-1)) false ∧
      step (step x) (p+1)=localRule (!x (p-1)) false b ∧
      step (step x) (p-1)=localRule (localRule (x (p-3)) (x (p-2)) (x (p-1)))
        (!x (p-2)) (!x (p-1)) ∧
      step (step x) (p-2)=localRule (localRule (x (p-4)) (x (p-3)) (x (p-2)))
        (localRule (x (p-3)) (x (p-2)) (x (p-1))) (!x (p-2)) := by
    rw [atStep (step x),atStep (step x),atStep (step x),atStep (step x),
      show p+1-1=p by omega,show p+1+1=p+2 by omega,
      show p-1-1=p-2 by omega,show p-1+1=p by omega,
      show p-2-1=p-3 by omega,show p-2+1=p-1 by omega,
      initial.1,initial.2,v,w,f,g]
    exact ⟨rfl,rfl,rfl,rfl⟩
  unfold Result
  dsimp only
  refine ⟨initial.1,initial.2,?_⟩
  have ck : k=0 ∨ k=1 := by omega
  rcases ck with rfl|rfl
  · have x0 : x (p-1)=h := by simpa using r.first
    have x1 : x (p-2)=(d ^^ (h && b)) := by simpa using r.second
    have x2 : x (p-3)=(e ^^ ((d || h) && b)) := by simpa using r.third
    rw [if_neg (by decide : ¬odd 0=true),atStep (step (step x)),z.1,z.2.1,z.2.2.1,x0,x1,x2]
    clear x0 x1 x2 r z v w f g initial l
    revert b h d e
    decide +kernel
  have x0 : x (p-1)=false := by simpa using r.clear 0 (by decide)
  have x1 : x (p-2)=h := by rw [←r.first];congr 1;omega
  have x2 : x (p-3)=(d ^^ (h && b)) := by rw [←r.second];congr 1;omega
  have x3 : x (p-4)=(e ^^ ((d || h) && b)) := by rw [←r.third];congr 1;omega
  rw [if_pos (by decide : odd 1=true),atStep (step (step x)),
    show p-1-1=p-2 by omega,show p-1+1=p by omega,
    z.1,z.2.1,z.2.2.1,z.2.2.2,x0,x1,x2,x3]
  clear x0 x1 x2 x3 r z v w f g initial l
  revert b h d e
  decide +kernel

theorem Track.compute (r : Track x p j true h d e) :
    Result (run x (j/2)) (p-↑(j/2:Nat)) (odd j) (odd (j/2)) h d e := by
  have f : Track x p (j%2+2*(j/2)) true h d e := by rw [Nat.mod_add_div];exact r
  have a := f.advance
  rw [Bool.true_xor] at a
  rw [show odd j=odd (j%2) by simp [odd]]
  exact short a (by omega)

end Rule30.Grid.Revisit.Majority.Higher.Triple
