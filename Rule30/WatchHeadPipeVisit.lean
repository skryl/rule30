import Rule30.WatchHeadPipeGate
import Rule30.WatchHeadCarry

/-!
A common memory location on ray −2 for all inputs. The scan reads
its old value. The answer obtained from two fresh writes determines
whether the next visit comes after one group of four sweeps or two.
-/
namespace Rule30.HeadPipe
open Ruler (frame add)
open HeadContact (probe write Reaches Stops reaches_iff stops_iff Train)

variable {x : Row} {y z : Bool}

theorem Machine.head (h : Machine y z x) : x 0=true :=
  congrArg State.v h.state

theorem Machine.twice (h : Machine y z x) :
    Machine y z (frame x 4096) ∧ frame x 4096 (-1)=x (-1) ∧
    frame x 4096 (-2)=(x (-2) ^^ (y || z)) := by
  obtain ⟨f,b,c⟩ := h.step
  obtain ⟨g,d,e⟩ := f.step
  rw [show 4096=2048+2048 by decide,add]
  refine ⟨g,?_,?_⟩
  · rw [d,b];simp [Bool.xor_assoc]
  rw [e,c,d,b]
  cases y <;> cases z <;> cases x (-1) <;> simp

def level (y z : Bool) (i : Nat) := (y || z).toNat+i
def period (y z : Bool) (i : Nat) := 2048*2^level y z i

theorem Machine.branch (h : Machine y z x) (p : x (-1)=false) :
    let r := frame x 2048
    let q := r (-1)
    q=(y || z) ∧ (Stops r 0 1 ↔ q=true) ∧
    (Reaches r 0 2 ↔ q=false) ∧ r (-2)=(x (-2) ^^ !q) := by
  have k := h.step
  dsimp only at k ⊢
  rw [stops_iff k.1.head (by decide),reaches_iff k.1.head]
  refine ⟨by rw [k.2.1,p,Bool.false_xor],?_,?_,k.2.2⟩
  · exact and_iff_right (fun _ _ _ => by omega)
  constructor
  · exact fun g => g (-1) (by decide) (by decide)
  intro a j b c
  rwa [show j= -1 by omega]

theorem Machine.visit (h : Machine y z x) (p : x (-1)=false) :
    let w := frame x (period y z 0)
    Machine y z w ∧ w (-1)=false ∧ w (-2)=(!x (-2)) := by
  cases a : (y || z)
  · have b := h.step
    rw [period,level,a]
    refine ⟨b.1,by exact b.2.1.trans (by rw [a,p];rfl),?_⟩
    exact b.2.2.trans (by rw [b.2.1,a,p];simp)
  have w := h.twice
  rw [period,level,a]
  exact ⟨w.1,w.2.1.trans p,w.2.2.trans (by rw [a];simp)⟩

def seed (y z : Bool) := row (start y z false false)

theorem prepared (y z : Bool) :
    Machine y z (seed y z) ∧ seed y z (-1)=false ∧ seed y z (-2)=false := by
  obtain ⟨u,v⟩ := load (start y z false false)
  have r : seed y z (-1)=false := congrArg State.r v
  have t : seed y z (-2)=false := congrArg State.t v
  refine ⟨⟨u,?_⟩,r,t⟩
  rw [r,t]
  exact v

def train (y z : Bool) : Train where
  seed := seed y z
  site := 0
  period := 2048
  active := by decide
  start := by
    obtain ⟨u,v,w⟩ := prepared y z
    refine ⟨u.head,?_⟩
    intro j hj
    by_cases p : j< -2
    · exact finite _ _ (.inl p)
    rcases (show j= -1 ∨ j= -2 by omega) with rfl|rfl
    · exact v
    exact w
  ready := (prepared y z).1.ready.returned.1

def slot (y z : Bool) (i : Nat) := (train y z).distance (level y z i)

/-- In particular the slot map and the stored bit itself have
the same physical location for all four choices at level zero. -/
theorem entry (y z : Bool) : slot y z 0=2 := by
  have k := (train y z).stop (level y z 0) 0
  rw [Nat.mul_one] at k
  refine Stops.unique (Nat.lt_of_le_of_lt (Nat.zero_le _)
    ((train y z).bounds (level y z 0)).1) (by decide) k ?_
  obtain ⟨m,r,t⟩ := prepared y z
  obtain ⟨g,u,v⟩ := m.visit r
  change Stops (frame (seed y z) (period y z 0)) 0 2
  rw [stops_iff g.head (by decide)]
  refine ⟨?_,v.trans (by rw [t];rfl)⟩
  intro j a b
  rwa [show j= -1 by omega]

theorem prepared_iff :
    (train y z).Armed (level y z 0) x ↔ Machine y z x ∧ x (-1)=false := by
  rw [Train.Armed,Train.ray,←slot,entry,show (train y z).site=0 by rfl]
  change (∀ j> -2, x j=seed y z j) ↔ _
  obtain ⟨h,b,t⟩ := prepared y z
  constructor
  · intro p
    refine ⟨⟨fun j hj => (p _ (by omega)).trans (h.ready _ hj),?_⟩,(p _ (by decide)).trans b⟩
    have e := h.state
    simp only [observe,start,State.mk.injEq] at e ⊢
    simp [p _ (by decide : (4:Int)> -2),p _ (by decide : (3:Int)> -2),
      p _ (by decide : (2:Int)> -2),p _ (by decide : (1:Int)> -2),
      p _ (by decide : (0:Int)> -2),e]
  rintro ⟨k,l⟩ j hj
  by_cases p : 5≤j
  · exact (k.ready _ p).trans (h.ready _ p).symm
  have d := h.state
  have f := k.state
  simp only [observe,start,State.mk.injEq] at d f
  have c : j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [d,f,b,l]

end Rule30.HeadPipe
