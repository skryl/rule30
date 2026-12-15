import Rule30.WatchHeadBeacon

/-!
At every tick each tap drives one earlier right-moving ray.
The result is the literal bit of the next tap at the next tick.
Arbitrary data on the right of the protected prefix are allowed.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fanout (observe width)
open Counter (tap)
open Ruler (frame)

/-- A power-of-two offset leaves an isolated low bit in the
width. A sentinel just past the last tap locates its gate. -/
def order (n : Nat) := max n (width n+4).log2
def half (n : Nat) := 2^order n
def gap (n : Nat) := 2*half n

theorem space (n : Nat) : width n+5≤gap n := by
  have h := Nat.lt_log2_self (n:=width n+4)
  have g : (width n+4).log2≤order n := Nat.le_max_right _ _
  have p : 2^(width n+4).log2≤2^order n := Nat.pow_le_pow_right (by decide) g
  rw [gap,half]
  rw [Nat.pow_succ] at h
  omega

theorem aligned (n : Nat) : 2^n ∣ half n :=
  Nat.pow_dvd_pow _ (Nat.le_max_left _ _)

def marker (n : Nat) : Int := -↑(gap n)+↑(width n)

def mount (z : Word) (x : Row) : Row := fun i =>
  if i< -4 then
    if i=marker z.length then true else Fanout.seed (before z) (i+↑(gap z.length))
  else x i

def tip (z : Word) (t : Nat) : Int := -↑(gap z.length)-2*(t:Int)

theorem advance (z : Word) (t : Nat) : tip z (t+1)=tip z t-2 := by
  unfold tip;omega

theorem projection (z : Word) (x : Row) (t : Nat) (i : Int)
    (h : i<↑(width z.length)) :
    frame (mount z x) t (tip z t+i)=Carrier.ray (Fanout.seed (before z)) t i := by
  induction t generalizing i with
  | zero =>
    have a := space z.length
    rw [Ruler.origin,mount,if_pos (by unfold tip;omega),if_neg (by unfold marker tip;omega),
      show tip z 0+i+↑(gap z.length)=i by unfold tip;omega]
    simp [Carrier.ray,run]
  | succ t ih =>
    rw [HeadPilot.tick,advance,show tip z t-2+i=tip z t+(i-2) by omega,
      show tip z t+(i-2)+1=tip z t+(i-1) by omega,
      show tip z t+(i-2)+2=tip z t+i by omega,
      ih _ (by omega),ih _ (by omega),ih _ h,Carrier.advance]

theorem root (z : Word) : Clock.Root (Fanout.seed z) := by
  have h := Fanout.prepared_prefix z
  have g := Counter.root.after (Fanout.phase z)
  have a := Fanout.room z.length
  exact ⟨fun j l => (h j (by omega)).trans (g.blank _ l),(h 0 (by omega)).trans g.high⟩

theorem edge (z : Word) (x : Row) (t : Nat) :
    Center.Edge (frame (mount z x) t) (tip z t) := by
  have a := Fanout.room z.length
  have h := (root (before z)).after t
  refine ⟨?_,?_⟩
  · have g := projection z x t 0 (by omega)
    rw [Int.add_zero] at g
    exact g.trans h.high
  intro i l
  have g := projection z x t (i-tip z t) (by omega)
  rw [show tip z t+(i-tip z t)=i by omega] at g
  exact g.trans (h.blank _ (by omega))

def cell (z : Word) (t i : Nat) := tip z t+↑(tap i)
def target (z : Word) (t i : Nat) := cell z t i-2
def value (z : Word) (x : Row) (t i : Nat) := frame (mount z x) t (cell z t i)

theorem below (z : Word) (t i : Nat) (a : i<z.length) :
    cell z t i< -4-2*(t:Int) := by
  have := Fanout.tap_lt a
  have := space z.length
  unfold cell tip
  omega

theorem input (z : Word) (x : Row) (s i : Nat) (a : i<z.length) :
    value z x (s+1) i=(observe z s)[i]'(by simpa using a) := by
  have g := Fanout.tap_lt a
  rw [value,cell,projection _ _ _ _ (by omega),raw z s i a]

theorem control (z : Word) (x : Row) (t i : Nat) (a : i<z.length) :
    value z x t i=Carrier.ray Counter.one (Fanout.phase (before z)+t) (tap i) := by
  have g := Fanout.tap_lt a
  rw [value,cell,projection _ _ _ _ (by omega),Carrier.add]
  exact (Fanout.prepared_prefix (before z)).after t _ (by rw [sameLength];omega)

theorem settled (z : Word) (t i : Nat) (a : i<z.length) :
    Counter.ready i≤Fanout.phase (before z)+t := by
  rw [Fanout.phase,Counter.start,sameLength]
  have := Counter.ready_mono (show i≤z.length-1 by omega)
  omega

theorem low (z : Word) (x : Row) (t i : Nat) (a : i<z.length) :
    frame (mount z x) t (cell z t i-1)=false := by
  have g := Fanout.tap_lt a
  rw [cell,show tip z t+↑(tap i)-1=tip z t+(↑(tap i)-1) by omega,
    projection _ _ _ _ (by omega)]
  have e := (Fanout.prepared_prefix (before z)).after t ((tap i:Int)-1)
    (by rw [sameLength];omega)
  rw [←Carrier.add] at e
  exact e.trans ((Counter.clock i).guard (settled z t i a))

theorem write (z : Word) (x : Row) (t i : Nat) (a : i<z.length) :
    frame (mount z x) (t+1) (target z t i)=
      (frame (mount z x) t (target z t i) ^^ value z x t i) := by
  rw [HeadPilot.tick,show target z t i+1=cell z t i-1 by unfold target;omega,
    show target z t i+2=cell z t i by unfold target;omega,low z x t i a]
  simp only [localRule,Bool.false_or,value]

theorem handoff (z : Word) (x : Row) (t i : Nat) :
    frame (mount z x) (t+1) (target z t i)=value z x (t+1) i := by
  rw [target,value,cell,cell,advance,show tip z t-2+↑(tap i)=tip z t+↑(tap i)-2 by omega]

theorem reuse (z : Word) (x : Row) (t i : Nat) (a : i<z.length) :
    let r := target z t i
    frame (mount z x) (t+2) (r-2)=
      (frame (mount z x) (t+1) (r-2) ^^ frame (mount z x) (t+1) r) := by
  dsimp only
  rw [handoff,show target z t i-2=target z (t+1) i by unfold target cell;rw [advance];omega]
  exact write z x (t+1) i a

theorem flip (z : Word) (x : Row) (t i : Nat) (a : i<z.length) :
    value z x (t+2^i) i=(!value z x t i) := by
  rw [control _ _ _ _ a,control _ _ _ _ a,←Nat.add_assoc]
  exact (Counter.clock i).flip _ (settled z t i a)

end Rule30.HeadBeacon
