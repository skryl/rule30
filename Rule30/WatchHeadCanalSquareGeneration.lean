import Rule30.WatchHeadCanalSquareSource

/-! The first marked command and its generated tape, at an
explicit date depending only on length. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue (launch silent)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed seed)
open Depth (Walk arm group line)

def baseIndex (n : Nat) := armSize n-1
def payload (n : Nat) := Ratio.payload (baseIndex n)
def index (n : Nat) :=
  let a := baseIndex n
  size n+Ratio.delay a+7*(4*(Depth.core a+1)+2)+14*(Depth.core a+1)+3
def address (n : Nat) := 3*index n
def rank (n : Nat) := launch (address n) (payload n)
def age (n : Nat) := rank n-launch 0 (intact n)
def time (n : Nat) := (seed program).P * age n

variable (n : Nat)

theorem expand : baseIndex n+1=armSize n :=
  Nat.sub_add_cancel (by have := sideFit n;omega)

theorem initial :
    let k := baseIndex n+1
    Walk (CTS.initial program (intact n)) (size n) (Ratio.stage (3*k) k) := by
  dsimp only
  rw [expand,←length n]
  exact Walk.pass (closed n (more n))

theorem walk :
    Walk (CTS.initial program (intact n)) (index n) (atPhase 3 (payload n)) := by
  dsimp only [index]
  rw [Nat.add_assoc _ _ 3]
  exact (((initial n).compose (Ratio.descent _)).compose (Ratio.reduced _)).compose (Ratio.terminal _)

theorem path : Couple.Path target (intact n) (index n) :=
  fun j h => ⟨(walk n).live (by simp [atPhase,payload,Ratio.payload]) j h,(walk n).2 j h⟩

theorem generated : state program (intact n) (index n)=atPhase 3 (payload n) := (walk n).1

theorem marked : Mark (state program (intact n) (index n)) := by
  rw [generated];exact ⟨rfl,rfl⟩

theorem source {w : Bits} (p : promised n w) :
    Reaches (CTS.initial program w) ↔ w=intact n := by
  constructor
  · intro e
    rcases p with l|⟨i,h,z,rfl⟩
    · exact l
    exact False.elim (never n i z (Nat.le_of_lt h) e)
  rintro rfl
  exact ⟨_,marked n⟩

theorem steady {w : Bits} (p : promised n w) (i : Nat) (a : Couple.Path target w i) :
    ¬CTS.halted (state program w i) := by
  rcases p with rfl|⟨k,h,z,rfl⟩
  · by_cases h : i<index n
    · exact (path n).live i h
    by_cases g : i=index n
    · rw [g,generated]
      intro u;cases u
    exact False.elim ((a _ (by omega)).2 (marked n))
  exact live n k z (Nat.le_of_lt h) _

theorem ageEq : age n=elapsed program (intact n) (index n) := by
  rw [elapsed,generated];rfl

theorem arrival : launch 0 (intact n)+age n=rank n := by
  have e := (Focus.Path.reaches (p:=program) (path n).live).2
  rw [generated] at e
  rw [ageEq];exact e

theorem bySize : index n≤deadline (size n) := by
  obtain ⟨i,l,g⟩ := (due (intact n)).mp ⟨_,marked n⟩
  have e : index n≤i := Nat.le_of_not_lt fun h => (path n i h).2 g
  rw [length] at l
  omega

theorem bound : time n≤Duel.budget (size n) := by
  have e := Couple.bounded target (intact n) (index n)
    (deadline (size n)+3) (by have := bySize n;omega)
  rw [length] at e
  rw [time,ageEq]
  exact e

end Rule30.SparseTag.Square
