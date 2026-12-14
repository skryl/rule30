import Rule30.WatchHeadContact
import Rule30.Center

/-!
Any leftmost 1 with a recurring right suffix launches an unbounded
sequence of scans. The address of the nearest 1 at launch n > 0 is
the exponent of 2 in n. Distances are computed by a finite search,
but the physical head needs no table of those distances.
-/
namespace Rule30.HeadContact
open Ruler (frame add origin same front)
open Arithmetic (Tape iterate Unitriangular Transform)
open Odometer (Clock blank)

structure Train where
  seed : Row
  site : Int
  period : Nat
  active : 0<period
  start : Center.Edge seed site
  ready : ∀ i≥site, frame seed period i=seed i

namespace Train
variable (e : Train)

def phase (n : Nat) := frame e.seed (e.period*n)

theorem zero : e.phase 0=e.seed := by rw [phase,Nat.mul_zero,origin]

theorem reset (n : Nat) : ∀ i≥e.site, e.phase n i=e.seed i := by
  induction n with
  | zero => rw [e.zero];exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    rw [phase,Nat.mul_succ,add]
    exact (same ih e.period i hi).trans (e.ready i hi)

theorem pulse (n : Nat) : e.phase n e.site=true :=
  (e.reset n _ (Int.le_refl _)).trans e.start.1

def memory (x : Row) : Tape := fun i => x (e.site-1-↑i)

def attach (v : Tape) : Row := fun i =>
  if i<e.site then v (e.site-1-i).toNat else e.seed i

def pass : Transform := fun v => e.memory (frame (e.attach v) e.period)

theorem here (v : Tape) (i : Nat) : e.attach v (e.site-1-↑i)=v i := by
  rw [attach,if_pos (by omega),show (e.site-1-(e.site-1-↑i)).toNat=i by omega]

theorem lawful : Unitriangular e.pass := by
  intro u v i a
  let j := e.site-1-↑i
  have right : ∀ k>j, e.attach u k=e.attach v k := by
    intro k hk
    simp only [attach]
    split
    · exact a _ (by unfold j at hk;omega)
    rfl
  change (frame (e.attach u) e.period j ^^ frame (e.attach v) e.period j)=(u i ^^ v i)
  by_cases eq : u i=v i
  · have h : ∀ k≥j, e.attach u k=e.attach v k := by
      intro k hk
      by_cases h : j=k
      · rw [←h];unfold j;rw [e.here,e.here,eq]
      exact right _ (by omega)
    simp [same h e.period _ (Int.le_refl _),eq]
  have diff : Rightmost (e.attach u) (e.attach v) j :=
    ⟨by unfold j;rw [e.here,e.here];exact eq,right⟩
  exact (show ∀ a b c d : Bool, a≠b → c≠d → (c ^^ d)=(a ^^ b) by decide)
    _ _ _ _ eq (front diff e.period).1

theorem restore (n : Nat) : e.attach (e.memory (e.phase n))=e.phase n := by
  funext i
  rw [attach]
  split
  · rw [memory,show e.site-1-↑(e.site-1-i).toNat=i by omega]
  exact (e.reset n i (by omega)).symm

theorem returns (n : Nat) : iterate e.pass n blank=e.memory (e.phase n) := by
  induction n with
  | zero =>
    funext i
    rw [e.zero,memory,e.start.2 _ (by omega)]
    rfl
  | succ n ih =>
    change e.pass (iterate e.pass n blank)=_
    rw [ih,pass,e.restore,phase,phase,Nat.mul_succ,add]

def spacing (i : Nat) := e.period*2^i

theorem positive (i : Nat) : 0<e.spacing i := Nat.mul_pos e.active (Nat.two_pow_pos _)

/-- The first two cells at the advancing left edge are both 1 at
every positive time. The second witness bounds the collision time
by the next visit to the same address. -/
theorem second (t : Nat) (pos : 0<t) :
    run e.seed t (e.site-↑t+1)=true := by
  cases t with
  | zero => omega
  | succ t =>
    have a := e.start.after t
    rw [show e.site-↑(t+1:Nat)+1=e.site-↑t by omega,run,step,
      a.2 _ (by omega),a.1]
    rfl

theorem live (i : Nat) :
    iterate e.pass (2^i) blank (2*e.spacing i-2)=true := by
  have pos := e.positive i
  rw [e.returns,memory,phase,frame]
  change run e.seed (e.spacing i) (e.site-1-↑(2*e.spacing i-2:Nat)+↑(e.spacing i))=true
  rw [show e.site-1-↑(2*e.spacing i-2:Nat)+↑(e.spacing i)=e.site-↑(e.spacing i)+1 by omega]
  exact e.second _ pos

def clock : Clock where
  step := e.pass
  lawful := e.lawful
  bound := fun i => 2*e.spacing i-2
  live := e.live

/-- Address i is on the ray with initial coordinate site-distance i. -/
def distance (i : Nat) := e.clock.tap i+1
def ray (i : Nat) := e.site-↑(e.distance i)

theorem bounds (i : Nat) : i<e.distance i ∧ e.distance i<2*e.spacing i := by
  have lo : i≤e.clock.tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := e.clock.grows i;omega
  have hi : e.clock.tap i≤2*e.spacing i-2 := e.clock.bounded i
  have := e.positive i
  unfold distance
  omega

theorem increasing {i j : Nat} (lt : i<j) : e.distance i<e.distance j :=
  Nat.succ_lt_succ (e.clock.increasing lt)

theorem state (n : Nat) : e.clock.state n=e.memory (e.phase n) := e.returns n

theorem cell (n i : Nat) :
    e.clock.state n (e.clock.tap i)=e.phase n (e.ray i) := by
  rw [e.state,memory,ray,distance]
  congr 1
  omega

private theorem trivialLaw : Unitriangular id := fun _ _ _ _ => rfl

/-- All digits can be decoded to arbitrary precision on one row. -/
def count (x : Row) (w : Nat) := e.clock.decode id (e.memory x) w

theorem decode (n w : Nat) : e.count (e.phase n) w=n%2^w := by
  apply e.clock.read trivialLaw
  intro i _
  rw [Clock.sample,e.state]
  rfl

theorem carry (n i : Nat) :
    e.phase (n+2^i) (e.ray i)=(!e.phase n (e.ray i)) := by
  rw [←e.cell,←e.cell]
  exact e.clock.flip trivialLaw n i

/-- The head always reaches tap i at multiples of 2^i. -/
theorem clear (i m : Nat) : Clear (e.phase (2^i*m)) e.site (e.distance i) := by
  intro j a b
  induction m with
  | zero => rw [Nat.mul_zero,e.zero];exact e.start.2 j b
  | succ m ih =>
    unfold distance at a
    have g := e.clock.same trivialLaw (2^i*m) i (e.site-1-j).toNat (by omega)
    simp only [id,e.state,memory,show e.site-1-↑(e.site-1-j).toNat=j by omega] at g
    rw [Nat.mul_succ,g,ih]

theorem value (i m : Nat) :
    e.phase (2^i*m) (e.ray i)=decide (m%2=1) := by
  induction m with
  | zero =>
    have := (e.bounds i).1
    rw [Nat.mul_zero,e.zero,ray,e.start.2 _ (by omega)]
    rfl
  | succ m ih =>
    rw [Nat.mul_succ,e.carry,ih]
    by_cases a : m%2=0
    · simp [a,show (m+1)%2=1 by omega]
    simp [show m%2=1 by omega,show (m+1)%2=0 by omega]

theorem reaches (i m : Nat) :
    Reaches (e.phase (2^i*m)) e.site (e.distance i) :=
  (reaches_iff (e.pulse _)).2 (e.clear i m)

theorem read (i m : Nat) :
    probe (e.phase (2^i*m)) e.site (e.distance i)=decide (m%2=1) :=
  ((e.clear i m).read (e.pulse _) (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds i).1)).trans
    (e.value i m)

theorem stop (i m : Nat) :
    Stops (e.phase (2^i*(2*m+1))) e.site (e.distance i) :=
  ⟨e.reaches i _,by rw [e.read];simp [show (2*m+1)%2=1 by omega]⟩

/-- Every positive launch encounters exactly one stopping address.
This classification uses only the launch number for the proof. -/
theorem all_launches (n : Nat) (pos : 0<n) :
    ∃ i, Stops (e.phase n) e.site (e.distance i) ∧
      ∀ j, Stops (e.phase n) e.site (e.distance j) → j=i := by
  obtain ⟨i,m,rfl⟩ := Ruler.decompose n pos
  refine ⟨i,e.stop i m,?_⟩
  intro j h
  have a := (e.bounds i).1
  have b := (e.bounds j).1
  have eq := Stops.unique (by omega) (by omega) h (e.stop i m)
  by_cases c : i<j
  · have := e.increasing c;omega
  by_cases d : j<i
  · have := e.increasing d;omega
  omega

end Train
end Rule30.HeadContact
