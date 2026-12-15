import Rule30.WatchHeadCanalOctetSource

/-! The first marked command and its generated tape, at an
explicit date depending only on length. -/
namespace Rule30.SparseTag.Octet
open Rotor.Front.Pair.Compass.Queue (launch silent)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed seed)
open Depth (Walk arm group line)

def payload (n : Nat) :=
  [true,false,false,false]++stream (arm ((n+1)/2) false++group ((n+1)/2))
def index (n : Nat) := size n+7*(n+1+1+n)+3
def address (n : Nat) := 3*index n
def rank (n : Nat) := launch (address n) (payload n)
def age (n : Nat) := rank n-launch 0 (intact n)
def time (n : Nat) := (seed program).P * age n

variable (n : Nat)

theorem initial : Walk (CTS.initial program (intact n)) (size n) (Ratio.stage (n+1) n) := by
  rw [←length n]
  exact Walk.pass (load _)

theorem finalPass :
    Walk (Ratio.stage (n+1) n) (7*(n+1+1+n)+3) (atPhase 3 (payload n)) := by
  have h := Walk.sweep (Ratio.mixed (n+1) n (by omega)) (token none)
  rw [lineSize,List.length_append,arm,List.length_append,Depth.count,Depth.count,
    List.length_cons,List.length_nil] at h
  rw [Ratio.stage,line,show arm n true=group n++[Duel.tag true] from rfl,
    ←List.append_assoc,stream_append,show stream [Duel.tag true]=token none from rfl]
  exact h.compose (Strike.third _)

theorem walk :
    Walk (CTS.initial program (intact n)) (index n) (atPhase 3 (payload n)) := by
  rw [index,Nat.add_assoc]
  exact (initial n).compose (finalPass n)

theorem path : Couple.Path target (intact n) (index n) :=
  fun j h => ⟨(walk n).live (by simp [atPhase,payload]) j h,(walk n).2 j h⟩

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
  · exact Depth.steady _ _ _ i a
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

end Rule30.SparseTag.Octet
