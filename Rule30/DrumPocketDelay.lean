import Rule30.DrumPocketFixed

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! Two consecutive emissions return at any two later blocks.
All other input and output pins are low throughout the program.
Only the diagnostic copy uses the optional flips. -/
open ThreadPair (plain carry pin tap)

def schedule (u v w k : Nat) : Op :=
  if k=u ∨ k=u+1 ∨ k=v ∨ k=w then .send else .hold

def pulse (a b : Bool) (d : Edits) (u v w k : Nat) : Bool :=
  if k=u then a else if k=u+1 then b else if k=v then a ^^ d u
  else if k=w then b ^^ d (u+1) else false

theorem pause (f : Program) (d : Edits) (a b : Bool) {i j : Nat}
    (l : i≤j) (h : ∀k,i≤k → k<j → f k=.hold) :
    bits f d a b j=bits f d a b i := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases u : i=j+1
    · rw [u]
    rw [bits,h j (by omega) (by omega),transfer]
    exact ih (by omega) (fun k x y=>h k x (by omega))

variable {u v w : Nat} (a b : Bool) (d : Edits)

theorem delayed (h : u+1<v) (m : v<w) (k : Nat) :
    signal (schedule u v w) d a b k=pulse a b d u v w k := by
  let f := schedule u v w
  have e0 : bits f d a b u=(a,b) := by
    rw [pause f d a b (Nat.zero_le u) (by
      intro i _ l;unfold f schedule;rw [if_neg (by omega)]),bits]
  have e1 : bits f d a b (u+1)=(b,a ^^ d u) := by
    rw [bits,e0,show f u=.send by simp [f,schedule],transfer]
  have e2 : bits f d a b v=(a ^^ d u,b ^^ d (u+1)) := by
    rw [pause f d a b (show u+2≤v by omega) (by
      intro i r l;unfold f schedule;rw [if_neg (by omega)]),bits,e1,
      show f (u+1)=.send by simp [f,schedule],transfer]
  have e3 : bits f d a b w=(b ^^ d (u+1),a ^^ d u ^^ d v) := by
    rw [pause f d a b (show v+1≤w by omega) (by
      intro i r l;unfold f schedule;rw [if_neg (by omega)]),bits,e2,
      show f v=.send by simp [f,schedule],transfer]
  change output (f k) (bits f d a b k).1=_
  rw [pulse]
  split
  · subst k;rw [e0,show f u=.send by simp [f,schedule]];rfl
  split
  · subst k;rw [e1,show f (u+1)=.send by simp [f,schedule]];rfl
  split
  · subst k;rw [e2,show f v=.send by simp [f,schedule]];rfl
  split
  · subst k;rw [e3,show f w=.send by simp [f,schedule]];rfl
  rw [show f k=.hold by unfold f schedule;rw [if_neg (by omega)]]
  rfl

variable {n k : Nat}

theorem diagnostic (h : u+1<v) (m : v<w) (l : k<n) :
    let f := schedule u v w
    let z := carry (entry f (tail n) n a b) (edits f d) k
    z (-1)=pulse a b d u v w k ∧ run z 7 0=(!(pulse a b d u v w k)) ∧
      run z 8 (-1)=pulse a b d u v w k := by
  have r := atPort (schedule u v w) (tail n) n a b d l
  rw [delayed a b d h m] at r
  exact r

theorem timed (h : u+1<v) (m : v<w) (l : k<n) :
    let z := seed (schedule u v w) n a b
    let y := pulse a b plain u v w k
    run z (95+39*k) (-44-18*(k:Int))=y ∧
    run z (102+39*k) (-43-18*(k:Int))=(!y) ∧
    run z (103+39*k) (-44-18*(k:Int))=y := by
  have r := orbit (schedule u v w) (tail n) n a b l
  rw [delayed a b plain h m] at r
  exact r

end Rule30.MovingReel.Pocket
