import Rule30.WatchHeadEmitter

/-!
One bit on ray −1 propagates through every sufficiently low ray.
The third cell after the advancing left edge and the original
right-moving ray carry the same bit at every positive tick.
-/
namespace Rule30.HeadEmitter
open Ruler (frame)
open HeadRom (Deck)

def edge (t : Nat) : Int := -2-2*↑t
def lip (c : Bool) (d : Deck) (t : Nat) (k : Int) := frame (seed c d) t (edge t+k)

theorem edgeAt (c : Bool) (d : Deck) (t : Nat) :
    Center.Edge (frame (seed c d) t) (edge t) := by
  have g := (first c d).after t
  refine ⟨?_,?_⟩
  · rw [frame,show edge t+↑t= -2-↑t by unfold edge;omega]
    exact g.1
  intro j a
  exact g.2 _ (by unfold edge at a;omega)

theorem along (c : Bool) (d : Deck) (t : Nat) (k : Int) :
    lip c d (t+1) k=localRule (lip c d t (k-2)) (lip c d t (k-1)) (lip c d t k) := by
  unfold lip
  rw [HeadPilot.tick,show edge (t+1)+k=edge t+(k-2) by unfold edge;omega,
    show edge t+(k-2)+1=edge t+(k-1) by omega,show edge t+(k-2)+2=edge t+k by omega]

theorem lead (c : Bool) (d : Deck) (t : Nat) : lip c d t 0=true := by
  rw [lip,Int.add_zero]
  exact (edgeAt ..).1

theorem runIn (c : Bool) (d : Deck) (t : Nat) :
    lip c d (t+1) 1=true ∧ lip c d (t+1) 2=false := by
  have base (s : Nat) : lip c d (s+1) 1=true := by
    have z : lip c d s (-1)=false := (edgeAt ..).2 _ (by omega)
    rw [along,show (1:Int)-2= -1 by decide,show (1:Int)-1=0 by decide,z,lead]
    simp [localRule]
  refine ⟨base _,?_⟩
  rw [along,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,lead]
  cases t with
  | zero =>
    have a : lip c d 0 2=true := rfl
    rw [a];simp [localRule]
  | succ t => rw [base];simp [localRule]

theorem conductor (c : Bool) (d : Deck) (t : Nat) :
    frame (seed c d) t (-1)=(c ^^ decide (t%2=1)) := by
  induction t with
  | zero => cases c <;> rfl
  | succ t ih =>
    rw [HeadPilot.tick,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
      ih,upper _ _ _ 0 (by decide),upper _ _ _ 1 (by decide),localRule,
      (HeadRom.drive ..).2]
    by_cases a : t%2=1
    · rw [decide_eq_true a,decide_eq_false (show (t+1)%2≠1 by omega)]
      cases c <;> rfl
    rw [decide_eq_false a,decide_eq_true (show (t+1)%2=1 by omega)]
    cases c <;> rfl

theorem echo (c : Bool) (d : Deck) (t : Nat) :
    lip c d (t+1) 3=frame (seed c d) (t+1) (-1) := by
  induction t with
  | zero => rw [lip,show edge (0+1)+3= -1 by decide]
  | succ t ih =>
    obtain ⟨a,b⟩ := runIn c d t
    rw [along,show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,a,b,ih]
    rw [HeadPilot.tick (seed c d) (t+1) (-1),show (-1:Int)+1=0 by decide,
      show (-1:Int)+2=1 by decide,upper _ _ _ 0 (by decide),upper _ _ _ 1 (by decide),
      localRule,localRule,(HeadRom.drive ..).2]
    cases frame (seed c d) (t+1) (-1) <;> rfl

theorem alternating (c : Bool) (d : Deck) (t : Nat) :
    lip c d (t+2) 3=(!lip c d (t+1) 3) := by
  obtain ⟨a,b⟩ := runIn c d t
  rw [along,show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,a,b]
  simp [localRule]

theorem fourth (c : Bool) (d : Deck) (t : Nat) : lip c d (t+3) 4=true := by
  have step (s : Nat) :
      lip c d (s+2) 4=(lip c d (s+1) 3 || lip c d (s+1) 4) := by
    rw [along,show (4:Int)-2=2 by decide,show (4:Int)-1=3 by decide,(runIn ..).2]
    simp [localRule]
  rw [step (t+1),step t,alternating]
  cases lip c d (t+1) 3 <;> rfl

theorem fifth (c : Bool) (d : Deck) (t : Nat) :
    lip c d (t+4) 5=lip c d (t+4) 3 := by
  rw [along,show (5:Int)-2=3 by decide,show (5:Int)-1=4 by decide,fourth,
    alternating _ _ (t+2)]
  simp [localRule]

theorem sixth (c : Bool) (d : Deck) (t : Nat) :
    lip c d (t+6) 6=lip c d (t+6) 3 := by
  have step (s : Nat) :
      lip c d (s+5) 6=(!(lip c d (s+4) 3 || lip c d (s+4) 6)) := by
    rw [along,show (6:Int)-2=4 by decide,show (6:Int)-1=5 by decide,
      fourth _ _ (s+1),fifth]
    simp [localRule]
  rw [step (t+1),step t,alternating _ _ (t+4),alternating _ _ (t+3)]
  cases lip c d (t+4) 3 <;> rfl

/-- Each ray below −7 receives the setting of the one program bit.
The two active trajectories are otherwise identical at the seed. -/
theorem everyRay (d : Deck) (j : Int) (a : j≤ -8) :
    ∃ t,∀ c : Bool,frame (seed c d) t j=(c ^^ decide (t%2=1)) := by
  by_cases z : j%2=1
  · let n := ((1-j)/2-1).toNat
    refine ⟨n+1,?_⟩
    intro c
    rw [show j=edge (n+1)+3 by unfold edge n;omega]
    exact (echo c d n).trans (conductor ..)
  let n := ((4-j)/2-6).toNat
  refine ⟨n+6,?_⟩
  intro c
  rw [show j=edge (n+6)+6 by unfold edge n;omega]
  exact (sixth c d n).trans ((echo c d (n+5)).trans (conductor ..))

def interval (j : Int) := 4*2^(-j).toNat

theorem returns (c : Bool) (d : Deck) (j : Int) (a : j≤ -8) (t : Nat) :
    frame (seed c d) (t+interval j) j=frame (seed c d) t j := by
  have f (i : Int) (h : i<0) :
      Cascade.frame (model c) (-3) (0+4) i=Cascade.frame (model c) (-3) 0 i := by
    have u := reset c 4 (Or.inl rfl) (-3-i) (by simp;omega)
    rw [Cascade.frame,Cascade.frame,run,Ruler.frame] at *
    rw [show (-3:Int)+↑(0+4:Nat)-i= -3-i+↑(4:Nat) by omega,
      show (-3:Int)+↑(0:Nat)-i= -3-i by omega,u]
  have g := Cascade.repeat_from_tail (model c) (-3) 0 4 f (-j).toNat t (-3-j) (by omega)
  rw [Nat.zero_add,Cascade.frame,Cascade.frame,
    show (-3:Int)+↑(t+4*2^(-j).toNat:Nat)-(-3-j)=j+↑(t+interval j:Nat) by unfold interval;omega,
    show (-3:Int)+↑t-(-3-j)=j+↑t by omega] at g
  rw [lower _ _ _ _ (by omega),lower _ _ _ _ (by omega)]
  exact g

theorem repeated (c : Bool) (d : Deck) (j : Int) (a : j≤ -8) (t n : Nat) :
    frame (seed c d) (t+interval j*n) j=frame (seed c d) t j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,returns _ _ _ a,ih]

/-- At any strobe, each specified deep ray still has arbitrarily late
literal differences caused by the single bit. No perturbation is made
during either orbit. -/
theorem active (d : Deck) (s : Nat) (j : Int) (a : j≤ -8) (bound : Nat) :
    ∃ u, bound<u ∧ frame (live false d s) u j≠frame (live true d s) u j := by
  obtain ⟨t,w⟩ := everyRay d j a
  let n := 32*s+1+bound+1
  have h : 0<interval j := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have l : n≤interval j*n := Nat.le_mul_of_pos_left _ h
  let u := t+interval j*n-(32*s+1)
  have e : 32*s+1+u=t+interval j*n := by unfold u;unfold n at *;omega
  refine ⟨u,by unfold u;unfold n at *;omega,?_⟩
  rw [live,live,←Ruler.add,←Ruler.add,e,repeated _ _ _ a,repeated _ _ _ a,w,w]
  cases decide (t%2=1) <;> decide

end Rule30.HeadEmitter
