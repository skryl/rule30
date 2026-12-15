import Rule30.CompassQueueFlareHeartbeat

/-!
A released wave distinguishes the entire future of every adjacent
stationary pair. This uses only left permutivity and the first two
consecutive zeroes at each of the translated Flare stations.
-/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)

/-- The observer always uses these same two absolute cells. -/
def reading (x : Row) (i : Int) (t : Nat) : Bool × Bool :=
  (run x t i, run x t (i+1))

private theorem back {a a' b c : Bool} (e : localRule a b c=localRule a' b c) :
    a=a' := by
  revert e;cases b <;> cases c <;> cases a <;> cases a' <;> decide

/-- Equal finite pair histories force agreement equally far west
at their starting ticks. -/
theorem western {x y : Row} {i : Int} {t u d : Nat}
    (a : ∀ j≤d, reading x i (t+j)=reading y i (u+j)) :
    reading x (i-d) t=reading y (i-d) u := by
  induction d generalizing t u with
  | zero => simpa using a 0 (Nat.zero_le _)
  | succ d ih =>
    have e := ih (t:=t) (u:=u) (fun j h => a j (by omega))
    have f := ih (t:=t+1) (u:=u+1) (fun j h => by
      rw [show t+1+j=t+(j+1) by omega,show u+1+j=u+(j+1) by omega]
      exact a (j+1) (by omega))
    simp only [reading,Prod.mk.injEq] at e f
    have l := f.1
    rw [run,run,step,step,e.1,e.2] at l
    rw [show i-↑(d+1:Nat)=i-d-1 by omega,reading,reading,Int.sub_add_cancel]
    exact Prod.ext (back l) e.1

private def roll (x : Row) (m : Nat) : Row := fun i => x (i-13*↑m)

private theorem advance (x : Row) (m t : Nat) :
    run (roll x m) t = roll (run x t) m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [roll,step]
    rw [show i-1-13*↑m=i-13*↑m-1 by omega,show i+1-13*↑m=i-13*↑m+1 by omega]

private theorem scan (x : Row) (m r : Nat) (i : Int) :
    word (roll x m) i r = word x (i-13*↑m) r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [word,word,ih,show i+1-13*↑m=i-13*↑m+1 by omega]
    rfl

variable {x : Row} {n k L : Nat}

private theorem west (h : Armed x (site n)) (m : Nat) :
    Armed (roll x m) (site (n+m)) := by
  constructor
  · intro i b
    rw [roll,h.1 _ (by unfold site at *;omega),
        show i-13*↑m-site n=i-site (n+m) by unfold site;omega]
  rw [scan,show site (n+m)-13*↑m=site n by unfold site;omega]
  exact h.2

private theorem emission (n m k : Nat) :
    release (roll x m) (site (n+m)) k ↔ release x (site n) k := by
  rw [release,release,advance,scan,
    show site (n+m)-13*↑m=site n by unfold site;omega]

private theorem firstWest (h : Armed x (site n)) (e : first x (L+2)) (m : Nat) :
    first (roll x m) (L+26*m+2) := by
  obtain ⟨k,b,r⟩ := (h.exact _).mp e
  apply ((west h m).exact _).mpr
  refine ⟨k,⟨(emission _ _ _).mpr b.1,?_⟩,by unfold flightTime at *;omega⟩
  exact fun j hj g => b.2 j hj ((emission _ _ _).mp g)

/-- Every additional thirteen sites west delay the first double
zero by exactly twenty-six ticks, without a bound on the distance. -/
theorem stations (h : Armed x (site n)) (e : first x (L+2)) (m : Nat) :
    let dark (t : Nat) := run x t (2-13*↑m)=false ∧ run x (t+1) (2-13*↑m)=false
    dark (L+26*m) ∧ ∀ i<L+26*m,¬dark i := by
  have a := Column.complete (west h m) (firstWest h e m)
  simpa only [Column.initialPair,Column.pair,advance,roll] using a

end Rule30.ForwardLoom.Echo
