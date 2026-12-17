import Rule30.PentaTollSwiftWakeDepthPeriod

/-!
A two-turn stationary loop with a shared western background for all
four input pairs. In one mode site 7 is the only varying cell of the
returning packet. Its complement appears one site west on the first
tick and returns to site 7. In the other mode the fixed alarm stays
silent forever. All launches are classified, including initial times.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
open Rule30.Two.Feedback
open Chart (Pair)
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

def enter (q b : Bool) := Key.last.addr (!q,b)
def transmit (q b : Bool) := Key.burst.addr (!q,b)
def phase (q : Bool) (m : Nat) := q ^^ decide (m%2=1)
def state (q b : Bool) (k : Nat) :=
  let c := phase q (k/2)
  if k%2=0 then enter c b else transmit c b

def advance (p : Pair) := Key.last.addr (!p.1,p.2)
def program : Toll.Program := fun k =>
  if k%2=0 then Key.last.slot Key.burst.addr else Key.burst.slot advance

def row (q b : Bool) := Toll.row program (enter q b)
def time (m : Nat) := 139074*m
def Ready (x : Row) (q b : Bool) := Toll.Ready x program 0 (state q b 0)

theorem zero (q : Bool) : phase q 0=q := by simp [phase]

theorem toggle (q : Bool) (m : Nat) : phase q (m+1)=(!phase q m) := by
  by_cases h : m%2=1
  · simp [phase,h,show (m+1)%2≠1 by omega]
  simp [phase,h,show (m+1)%2=1 by omega]

theorem entered (q b : Bool) (m : Nat) : state q b (2*m)=enter (phase q m) b := by
  simp [state,show 2*m/2=m by omega,show 2*m%2=0 by omega]

theorem sent (q b : Bool) (m : Nat) : state q b (2*m+1)=transmit (phase q m) b := by
  simp [state,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega]

theorem cycle (k : Nat) : Toll.Repeats program k 2 := by
  refine ⟨by decide,fun i _ => ?_⟩
  simp only [program,show (i+2)%2=i%2 by omega]

theorem runs (q b : Bool) : Toll.Runs program 0 (state q b) := by
  intro k
  rw [Nat.zero_add]
  obtain ⟨m,e⟩ : ∃ m,k=2*m ∨ k=2*m+1 := ⟨k/2,by omega⟩
  rcases e with rfl|rfl
  · rw [entered,sent,program,if_pos (by omega)]
    exact Key.last.carries Key.burst.addr (!phase q m,b)
  rw [sent,show 2*m+1+1=2*(m+1) by omega,entered,toggle,program,if_neg (by omega)]
  exact Key.burst.carries advance (!phase q m,b)

theorem initial (q b : Bool) : state q b 0=enter q b :=
  (entered q b 0).trans (by rw [zero])

theorem seeded (q b : Bool) : Ready (row q b) q b := by
  rw [Ready,initial]
  exact Toll.seed _ _

def source (w : List Bool) := enter (w[0]?.getD false) (w[1]?.getD false)
def machine := Toll.code program 0 2 (enter false false) source

theorem installed (q b : Bool) : machine.row [q,b]=row q b := by
  have h := (cycle 0).built (runs false false) source [q,b]
  rw [initial] at h
  exact h

variable {x : Row} {q b : Bool}

theorem turn (h : Ready x q b) (k : Nat) :
    Toll.Ready (run x (69537*k)) program k (state q b k) := by
  have e := Toll.Ready.after h (runs q b) k
  rwa [Nat.zero_add] at e

theorem even (h : Ready x q b) (m : Nat) :
    Toll.Ready (run x (time m)) program (2*m) (enter (phase q m) b) := by
  have a := turn h (2*m)
  rwa [entered,show 69537*(2*m)=time m by unfold time;omega] at a

theorem odd (h : Ready x q b) (m : Nat) :
    Toll.Ready (run x (time m+69537)) program (2*m+1) (transmit (phase q m) b) := by
  have a := turn h (2*m+1)
  rwa [sent,show 69537*(2*m+1)=time m+69537 by unfold time;omega] at a

theorem alarm (h : Ready x q b) (t : Nat) :
    Toll.plate.fires (run x t) ↔ b=true ∧ ∃ m,t=time m+11235 ∧ phase q m=true := by
  have off : ∀ a c : Bool,enter a c≠2 := by decide +kernel
  have onState : ∀ a c : Bool,transmit a c=2 ↔ a=true ∧ c=true := by decide +kernel
  rw [Toll.Ready.spatial h (runs q b)]
  constructor
  · rintro ⟨k,e,v⟩
    obtain ⟨m,l⟩ : ∃ m,k=2*m ∨ k=2*m+1 := ⟨k/2,by omega⟩
    rcases l with rfl|rfl
    · rw [sent,onState] at v
      exact ⟨v.2,m,by unfold Toll.anchor Rule30.HiddenTile.Holly.Home.period at e;unfold time;omega,v.1⟩
    rw [show 2*m+1+1=2*(m+1) by omega,entered] at v
    exact False.elim (off _ _ v)
  rintro ⟨c,m,e,v⟩
  refine ⟨2*m,by unfold Toll.anchor Rule30.HiddenTile.Holly.Home.period;unfold time at e;omega,?_⟩
  rw [sent,onState]
  exact ⟨v,c⟩

theorem sparse (h : Ready x q b) (t : Nat) :
    Toll.sparse (run x) t ↔ Toll.plate.fires (run x t) :=
  ((Toll.Ready.screen h (runs q b)).taps t).trans (Toll.Ready.spatial h (runs q b) t).symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
