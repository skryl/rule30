import Rule30.BobbinLogicBranchPair

/-! Any three distinct cursors already admit a forbidden request. Even
dropping the common first shift requirement, two identities and one
single 0 placed in a suitable order cannot be assigned jointly. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
set_option Elab.async false

def Pattern (i j k : Digit) := j-i=1 ∧ (k-i=2 ∨ k-i=3)

theorem blocked {f : Digit → Digit} {d : Digit} (a : Fits f 0 []) (b : Fits f 1 [])
    (c : Fits f d [0]) (e : d=2 ∨ d=3) : False := by
  have z (x : Digit) : 0+x=x := by decide +revert
  have r (x : Digit) : x+0=x := by decide +revert
  have s (x : Digit) : x-0=x := by decide +revert
  have x : f 0=0 := a.1
  have y : f 1=0 := b.1
  have w : f d=0 := c.1
  have t : sum f+f 0-f 1=0 := b.2
  rw [x,y,r,s] at t
  have l : sum f+f 4-f 0=0 := a.2
  rw [t,z,x,s] at l
  have v : sum f+f (d-1)-f d=1 := c.2
  rw [t,z,w,s] at v
  rcases e with rfl|rfl
  · exact (show (0 : Digit)≠1 by decide) (y.symm.trans v)
  rw [sum,x,y,w,l,z,z,r,r] at t
  exact (show (0 : Digit)≠1 by decide) (t.symm.trans v)

theorem Pattern.forbidden {i j k : Digit} (p : Pattern i j k) (n : Nat) (w : Tape)
    (a : Same (n+2) (sec w i) []) (b : Same (n+2) (sec w j) [])
    (c : Same (n+2) (sec w k) [0]) : False := by
  let f := shifts (sec w)
  have aux {q : Digit} {u : Tape} (h : Same (n+2) (sec w q) u) : Fits f q u :=
    ⟨h.matchEq.1,(necessary w q).symm.trans h.matchEq.2⟩
  have e : 0-(0-i)=i := (show ∀x : Digit,0-(0-x)=x by decide) _
  have g (x : Digit) : x-i-(0-i)=x := (show ∀x y : Digit,x-y-(0-y)=x by decide) x i
  have s : 1-(0-i)=j := by rw [←p.1,g]
  exact blocked ((aux a).rollBy _ e) ((aux b).rollBy _ s) ((aux c).rollBy _ (g k)) p.2

def Triple (n : Nat) (i j k : Digit) :=
  ∀u v z, ∃w,Same n (sec w i) u ∧ Same n (sec w j) v ∧ Same n (sec w k) z

theorem noTriple (n : Nat) (i j k : Digit) (a : i≠j) (b : i≠k) (c : j≠k) :
    ¬Triple (n+2) i j k := by
  have possibilities (x y z : Digit) : x≠y → x≠z → y≠z →
      Pattern x y z ∨ Pattern y x z ∨ Pattern x z y ∨
      Pattern z x y ∨ Pattern y z x ∨ Pattern z y x := by
    unfold Pattern
    decide +revert +kernel
  intro h
  rcases possibilities i j k a b c with p|p|p|p|p|p
  · obtain ⟨w,x,y,z⟩ := h [] [] [0]
    exact p.forbidden n w x y z
  · obtain ⟨w,x,y,z⟩ := h [] [] [0]
    exact p.forbidden n w y x z
  · obtain ⟨w,x,y,z⟩ := h [] [0] []
    exact p.forbidden n w x z y
  · obtain ⟨w,x,y,z⟩ := h [] [0] []
    exact p.forbidden n w z x y
  · obtain ⟨w,x,y,z⟩ := h [0] [] []
    exact p.forbidden n w y z x
  · obtain ⟨w,x,y,z⟩ := h [0] [] []
    exact p.forbidden n w z y x

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
