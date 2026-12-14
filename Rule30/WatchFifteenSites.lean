import Rule30.WatchFifteenRun

/-!
Physical control and count cells. The current marker and the two
control sites set the delay and the following marker. Both choices
of marker are revisited on the same undisturbed evolution.
-/
namespace Rule30.Watched.Control.Fifteen

def Depth (s : Row) (k : Nat) :=
  ∃ x, x%32768≠16332 ∧ ∀ i : Nat, s (1+↑i)=(pack k x).testBit i

private theorem order {s : Row} {j k : Nat} (u : Depth s j) (v : Depth s k) : k≤j := by
  obtain ⟨x,a,b⟩ := u
  obtain ⟨y,_,d⟩ := v
  have e : pack j x=pack k y := Nat.eq_of_testBit_eq (fun i => (b i).symm.trans (d i))
  apply Classical.byContradiction
  intro h
  have f := count k y (i:=j) (by omega)
  rw [←e,extract] at f
  exact a f

theorem Depth.unique {s : Row} {j k : Nat} (u : Depth s j) (v : Depth s k) : j=k :=
  Nat.le_antisymm (order v u) (order u v)

def site (k i : Nat) : Int := 1+↑(15*k+i)
def digit (s : Row) (k : Nat) := s (site k 0)
def change (s : Row) (k : Nat) := s (site k 13) && !s (site k 18)
def delay (s : Row) (k : Nat) := 9*pace (change s k) (digit s k)

variable {i : Phase} {x : Nat}

theorem read (d x j : Nat) : seed d x (site d j)=x.testBit j := by
  rw [seed,state,site,Control.right,←Nat.testBit_shiftRight,extract]

theorem Word.depth (h : Word i x) (k : Nat) : Depth (seed k x) k :=
  ⟨_,h.controls.1,Control.right _ _⟩

theorem Word.nine (h : Word i x) (k : Nat) :
    Depth (run (seed (k+1) x) 9) k := by
  have a : safe 1 (block x)=true := by
    have t := h.step.1
    have c : cost i=1+(cost i-1) := by unfold cost;repeat' first | split | omega
    rw [c,(together _ _ _).1,Bool.and_eq_true] at t
    exact t.1
  obtain ⟨p,q⟩ := shifted a k
  have z := (follow p).eq
  rw [q] at z
  change run (seed (k+1) x) 9=_ at z
  rw [z]
  exact ⟨_,h.controls.2.2.2.2.2,Control.right _ _⟩

theorem Word.signals (h : Word i x) (k : Nat) :
    digit (seed k x) k=mark i ∧ change (seed k x) k=flip i ∧
    delay (seed k x) k=9*cost i ∧ seed k x (site k 3)=(!mark i) := by
  obtain ⟨_,a,b,c,_⟩ := h.controls
  rw [delay,digit,change,read,read,read,read]
  change reading x=_ ∧ toggler x=_ ∧ 9*pace (toggler x) (reading x)=_ ∧ _
  rw [a,b,c,(phase_timing i).2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Word.update (h : Word i x) (n k : Nat) :
    let s := seed (k+1+n) x
    let v := run s (elapsed i n)
    let w := run v (delay v (k+1))
    Depth v (k+1) ∧ Depth (run v 9) k ∧ Depth w k ∧
    digit w k=(digit v (k+1) ^^ change v (k+1)) ∧
    (k=0 → First v (delay v (k+1)+(if digit w k then 0 else 7))) := by
  dsimp only
  rw [(h.travel n (k+1)).eq]
  have z := (h.drain n (k+1)).1
  obtain ⟨a,b,c,_⟩ := z.signals (k+1)
  rw [a,b,c]
  obtain ⟨p,q⟩ := shifted z.step.1 k
  have t := follow p
  rw [q] at t
  change Gap (seed (k+1) _) _ (seed k (move (index i n) (after i x n))) at t
  rw [t.eq,(z.step.2.signals k).1,(phase_timing (index i n)).1]
  refine ⟨z.depth _,z.nine _,z.step.2.depth _,rfl,?_⟩
  intro e
  subst k
  rw [←(phase_timing (index i n)).1]
  exact t.completes z.step.2.end_time

def slow (extra : Nat) := 0x16937898+2^29*extra

theorem enters (extra : Nat) : Word 7 (slow extra) := by
  refine ⟨0,by decide,?_⟩
  rw [show Cover.width (family 7) 0=29 by decide,show Cover.word (family 7) 0=0x16937898 by decide]
  unfold slow;omega

end Rule30.Watched.Control.Fifteen
