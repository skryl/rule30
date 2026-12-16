import Rule30.DoubleRelayBobbinTrackQuietRelay

/-! A two-phase memory waiting for the first remote one. In moving
coordinates the stored digit lives at offset 2. At every tick before
the read, the two cells directly above the gate have OR one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
set_option Elab.async false

def duration (m : Nat) := 2*m+4
def distance (m : Nat) := 4*m+6

def atRay (x : Row) (a : Int) (s : Nat) (i : Int) := run x s (a+↑s+i)

def phase (b : Bool) (s : Nat) := b && decide (s%2=1)

structure Ready (x : Row) (a : Int) (m : Nat) (b : Bool) : Prop where
  lower : x a=true
  neighbor : x (a+1)=false
  data : x (a+2)=b
  blank : ∀i,a+2<i → i<a+↑(distance m) → x i=false
  mark : x (a+↑(distance m))=true

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem next (s : Nat) (i : Int) :
    atRay x a (s+1) i=localRule (atRay x a s i) (atRay x a s (i+1)) (atRay x a s (i+2)) := by
  rw [atRay,run,Rule30.step,atRay,atRay,atRay]
  congr 2 <;> omega

theorem Ready.gap (h : Ready x a m b) (s : Nat) (i : Int)
    (l : a+↑s+2<i) (u : i<a+↑(distance m)-↑s) : run x s i=false := by
  induction s generalizing i with
  | zero => exact h.blank _ (by omega) (by omega)
  | succ s ih =>
    rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega)]
    rfl

theorem Ready.memory (h : Ready x a m b) (s : Nat) (l : s≤2*m+1) :
    atRay x a s 0= !phase b s ∧ atRay x a s 1=phase b s ∧ atRay x a s 2=b := by
  induction s with
  | zero => simp [atRay,run,h.lower,h.neighbor,h.data,phase]
  | succ s ih =>
    obtain ⟨u,v,e⟩ := ih (by omega)
    have f : atRay x a s 3=false := h.gap _ _ (by omega) (by unfold distance;omega)
    have g : atRay x a s 4=false := h.gap _ _ (by omega) (by unfold distance;omega)
    rw [next,next,next]
    change localRule _ (atRay x a s 1) (atRay x a s 2)=_ ∧
      localRule _ (atRay x a s 2) (atRay x a s 3)=_ ∧
      localRule _ (atRay x a s 3) (atRay x a s 4)=_
    rw [u,v,e,f,g]
    have d : decide ((s+1)%2=1)= !decide (s%2=1) := by
      by_cases k : s%2=1 <;> simp [k] <;> omega
    unfold phase
    rw [d]
    cases b <;> cases decide (s%2=1) <;> decide

def front (x : Row) (a : Int) (m s : Nat) (i : Int) :=
  run x s (a+↑(distance m)-↑s+i)

theorem time (m s : Nat) (i : Int) :
    front x a m (s+1) i=localRule (front x a m s (i-2))
      (front x a m s (i-1)) (front x a m s i) := by
  simp only [front,run,Rule30.step]
  congr 2 <;> omega

theorem Ready.first (h : Ready x a m b) (s : Nat) (l : s≤2*m+1) :
    front x a m s 0=true := by
  induction s with
  | zero => simp [front,run,h.mark]
  | succ s ih =>
    rw [time,ih (by omega)]
    have f (i : Int) (p : -2≤i) (q : i<0) : front x a m s i=false :=
      h.gap _ _ (by unfold distance;omega) (by omega)
    rw [f _ (by decide) (by decide),f _ (by decide) (by decide)]
    rfl

theorem Ready.second (h : Ready x a m b) (s : Nat) (l : s≤2*m) :
    front x a m (s+1) 1=true := by
  have f : front x a m s (1-2)=false := h.gap _ _ (by unfold distance;omega) (by omega)
  rw [time,f,show (1:Int)-1=0 by decide,h.first s (by omega)]
  rfl

theorem Ready.waiting (h : Ready x a m b) (s : Nat) (l : s<2*m+2) :
    atRay x a s 3=false := h.gap _ _ (by omega) (by unfold distance;omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
