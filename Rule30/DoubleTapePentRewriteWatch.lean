import Rule30.DoubleTapePentRewriteMarker

/-!
Each stationary delimiter reports the incoming bit before a remote
rewrite. Distances and payloads may vary arbitrarily within one duration
budget. No lower bound is imposed on distance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
open Routing.Op
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false

def valid (p : Program) := ∀ i b, ((p i).output b).val≤2
def fits (m : Nat) (p : Program) := valid p ∧ ∀ i, 807+(p i).period≤1212*m
def alarm (m : Nat) := Three.Safe.alarm (3*m)
def period (m : Nat) (p : Program) (i : Nat) := wait m+(p i).period
def clock (m : Nat) (p : Program) : Nat → Nat
  | 0 => 0
  | i+1 => clock m p i+period m p i

def load (m : Nat) (v : Pass) (y : Row) := cover m (v.make y)

def build (m : Nat) (p : Program) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => load m (p i) (build m p (i+1) n)

def tape (m : Nat) (p : Program) (i : Nat) : Row := fun j => build m p i (-j).toNat j

def label (q : Bool) : Three.State := if q then 2 else 0

def input (m : Nat) (p : Program) (q : Bool) : Row := fun j =>
  if j< -2 then tape m p 0 (j+2) else Three.select (Three.seed 2) (label q) j

def Opening (x : Row) (q : Bool) := ∃ r, Three.Mode x r ∧ high r=q

def Ready (m : Nat) (p : Program) (i : Nat) (x : Row) (q : Bool) :=
  Down x (tape m p i) ∧ Opening x q

variable {p : Program} {m n k i t : Nat} {q : Bool} {x y : Row}

theorem preserve (m : Nat) (v : Pass) (e : Pins x n y) :
    Pins (load m v x) (wait m+v.period+n) (load m v y) := by
  rw [Nat.add_assoc]
  exact cover.pins _ (v.preserve e)

theorem built (m : Nat) (p : Program) (i : Nat) {u : Nat} (hn : k≤n) (hu : k≤u) :
    Pins (build m p i n) k (build m p i u) := by
  induction k generalizing n u i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases u with
      | zero => omega
      | succ u =>
        rw [build,build]
        exact fun j lo hi => preserve m (p i) (ih (i+1) (by omega : k≤n) (by omega : k≤u))
          j (by unfold wait;omega) hi

theorem pins (m : Nat) (p : Program) (i n : Nat) :
    Pins (tape m p i) n (build m p i n) :=
  fun j lo hi => built m p i (Nat.le_refl (-j).toNat) (by omega) j (by omega) hi

theorem supply (m : Nat) (p : Program) (i : Nat) :
    LeftEq (tape m p i) (load m (p i) (tape m p (i+1))) := by
  intro j hi
  let k := (-j).toNat
  have e := pins m p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans (preserve m (p i) (pins m p (i+1) k) j (by unfold k;omega) hi).symm

theorem start (m : Nat) (p : Program) (q : Bool) : Ready m p 0 (input m p q) q := by
  refine ⟨?_,label q,((Three.seed_ready 2).select (label q)).copy fun _ _ =>
    if_neg (by omega),by cases q <;> rfl⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem single (m : Nat) (p : Program) (j : Int) :
    input m p false j≠input m p true j ↔ j= -2 := by
  by_cases e : j= -2
  · subst j;simp [input,Three.select,label]
  simp [input,Three.select,label,e]

theorem blank (m : Nat) (p : Program) (q : Bool) (j : Int) (hi : 22≤j) :
    input m p q j=false := by
  rw [input,if_neg (by omega),Three.select,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact Three.seed_blank _ _ hi

theorem Ready.prepared (a : Ready m p i x q) : Down x (load m (p i) (tape m p (i+1))) :=
  LeftEq.trans a.1 (supply m p i)

theorem Ready.here (a : Ready m p i x q) :
    ∃ r, Three.Safe.Here (3*m) x r ∧ high r=q := by
  obtain ⟨r,b,e⟩ := a.2
  exact ⟨r,mark (m:=m) (y:=(p i).make (tape m p (i+1))) a.prepared b,e⟩

theorem Ready.launch (a : Ready m p i x q) :
    Down (run x (wait m)) ((p i).make (tape m p (i+1))) ∧ Signal (run x (wait m)) q := by
  obtain ⟨r,b,rfl⟩ := a.2
  have d := leave (m:=m) (y:=(p i).make (tape m p (i+1))) a.prepared b
  exact ⟨d.1,sends d.2⟩

theorem Ready.trace (a : Ready m p i x q) :
    (p i).Trace (run x (wait m+(p i).date)) (tape m p (i+1)) ((p i).digit ^^ q) := by
  rw [run_add]
  exact Pass.natural a.launch.1 a.launch.2

theorem Ready.step (a : Ready m p i x q) (v : valid p) :
    Ready m p (i+1) (run x (period m p i)) (active ((p i).next q)) := by
  have d := Pass.send (p:=p i) a.launch.1 a.launch.2
  rw [period,run_add]
  exact ⟨d.1,_,small d.2 (v i _),high_trit _⟩

theorem execute (m : Nat) (v : valid p) (q : Bool) (i : Nat) :
    Ready m p i (run (input m p q) (clock m p i)) (state p q i) := by
  induction i with
  | zero => exact start m p q
  | succ i ih =>
    rw [clock,run_add]
    exact ih.step v

theorem command_bit (m : Nat) (v : valid p) (q : Bool) (i : Nat) :
    run (input m p q) (clock m p i+(wait m+(p i).date)) (p i).site=
      ((p i).digit ^^ state p q i) := by
  rw [run_add]
  exact (execute m v q i).trace.pin

theorem later (m : Nat) (p : Program) (i k : Nat) :
    clock m p i+k≤clock m p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [←Nat.add_assoc i k 1,clock,period,wait];omega

theorem repeated (m : Nat) (h : ∀ j, i≤j → p (j+k)=p j) :
    tape m p (i+k)=tape m p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build m p (j+k) n=build m p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem periodic (m : Nat) (v : valid p) (q : Bool) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → p (j+k)=p j) : eventuallyRepeats (input m p q) := by
  have l := later m p i k
  apply half_period (clock m p (i+k)) (clock m p i) (clock m p (i+k)-clock m p i)
    (-2-(clock m p (i+k):Int)) (by omega)
  intro j hi
  let r := j+clock m p (i+k)+2
  have neg : r<0 := by unfold r;omega
  have a := (execute m v q (i+k)).1 r neg
  have b := (execute m v q i).1 r neg
  rw [repeated m h,shift] at a
  rw [shift] at b
  rw [Ruler.frame,Ruler.frame,
    show j+↑(clock m p (i+k)-clock m p i:Nat)+↑(clock m p i)=r+ -2 by unfold r;omega,
    show j+↑(clock m p (i+k):Nat)=r+ -2 by unfold r;omega]
  exact a.trans b.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
