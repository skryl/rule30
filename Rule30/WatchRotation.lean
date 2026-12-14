import Rule30.WatchQuarter

/-!
A pair of signals travels left while the remaining block count
decreases. Their binary value increases by one modulo four.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

def first (u : Bool) (n : Nat) := decide ((n+u.toNat)%2=1)
def second (u v : Bool) (n : Nat) := decide ((n+u.toNat+2*v.toNat)%4≥2)

variable {x : Nat} {u v : Bool}

theorem zero (u v : Bool) : first u 0=u ∧ second u v 0=v := by cases u <;> cases v <;> decide

theorem sum (u v : Bool) (n : Nat) :
    (first u n).toNat+2*(second u v n).toNat=(n+u.toNat+2*v.toNat)%4 := by
  cases a : first u n <;> cases b : second u v n <;> simp [first,second] at * <;> omega

theorem rotation (u v : Bool) (n : Nat) :
    first u (n+1)=first (!u) n ∧ second u v (n+1)=second (!u) (v ^^ u) n := by
  cases u <;> cases v <;> simp [first,second] <;> omega

theorem Word.advance (h : Word x u v) (n : Nat) :
    Word (after x n) (first u n) (second u v n) := by
  induction n generalizing x u v with
  | zero =>
    rw [(zero u v).1,(zero u v).2]
    exact h
  | succ n ih =>
    rw [(rotation u v n).1,(rotation u v n).2]
    exact ih h.step

def port (n : Nat) : Int := 4+↑(12*n)
def carry (n : Nat) : Int := 29+↑(12*n)

theorem counter (h : Word x u v) (k n : Nat) :
    let s := seed (k+n) x
    let z := run s (30*n)
    First s (30*(k+n)) ∧ z (port k)=first u n ∧ z (carry k)=second u v n := by
  dsimp only
  rw [(transport h.tag.odd n k).eq,
    show port k=1+↑(12*k+3) by unfold port;omega,
    show carry k=1+↑(12*k+28) by unfold carry;omega,read,read]
  exact ⟨report h.tag.odd _,(h.advance n).value⟩

theorem increment (h : Word x u v) (k n : Nat) :
    let s := seed (k+1+n) x
    let z := run s (30*n)
    let w := run s (30*n+30)
    w (port k)=(!z (port (k+1))) ∧ w (carry k)=(z (carry (k+1)) ^^ z (port (k+1))) := by
  obtain ⟨_,a,b⟩ := counter h (k+1) n
  dsimp only at *
  rw [a,b,run_add,(transport h.tag.odd n (k+1)).eq,
    show 30=30*1 by rfl,(transport (active h.tag.odd n) 1 k).eq,
    show port k=1+↑(12*k+3) by unfold port;omega,
    show carry k=1+↑(12*k+28) by unfold carry;omega,read,read]
  exact (h.advance n).step.value

end Rule30.Watched.Control.Twelve.Quarter
