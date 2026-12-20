import Rule30.LampStopOctaveLookup

/-!
Each address holds a literal followed by a copy of the same continuation.
The compensating reverse-sign count makes the complete entry traversable
in constant net displacement. Nothing in the initial tape chooses the
address in advance. Only the physical trajectory determines which
literal is read at a stationary site.
-/
namespace Rule30.LampStop.Octave.Lookup
open HiddenFollow.Phase
open Wander (Cmd space time value)

structure Stage where
  data : List Bool
  table : Nat → Bool

def Stage.address (s : Stage) (d : Bool) := index d s.data
def Stage.fetch (s : Stage) (d : Bool) := s.table (s.address d)
def compute : List Stage → Bool → Bool
  | [],d => d
  | s::u,d => compute u (s.fetch d)

def pitch : List Stage → Nat
  | [] => 1
  | s::u => 2+pitch u*(184*s.data.length+1)

def stations : List Stage → Int
  | [] => 0
  | s::u => (↑(pitch u)*(3094*(92*↑s.data.length))+3094)+stations u

def repair : List Stage → Bool → List Cmd
  | [],_ => []
  | s::u,d => gate (!d)++weights (pitch u) s.data

def line (f : Nat → List Cmd) : Nat → List Cmd
  | 0 => []
  | n+1 => line f n++f n

def entry (u : List Stage) (v : List Cmd) (b : Bool) := gate b++(v++repair u b)
def program : List Stage → List Cmd
  | [] => []
  | s::u =>
    weights (pitch u) s.data++
    line (fun i => entry u (program u) (s.table i)) (2*s.data.length+1)

def book (s : Stage) (u : List Stage) (n : Nat) :=
  line (fun i => entry u (program u) (s.table i)) n

def whole (u : List Stage) (v : List Cmd) :=
  ∀d, ∃e, Flight d v (↑(pitch u)*3094) e

theorem pages {u : List Stage} (h : ∀b, whole u (entry u (program u) b))
    (s : Stage) (d : Bool) (n : Nat) :
    ∃e, Flight d (book s u n) (↑(pitch u)*(3094*↑n)) e := by
  induction n with
  | zero => exact ⟨d,(Flight.empty d).move (by simp)⟩
  | succ n ih =>
    obtain ⟨b,a⟩ := ih
    obtain ⟨e,l⟩ := h (s.table n) b
    exact ⟨e,(a.next l).move (by rw [Int.natCast_succ,Int.mul_add,Int.mul_add,Int.mul_one])⟩

private theorem balance_distance (k n a c : Nat) (h : a+c=2*n) :
    (3094:Int)+(↑k*(3094*(92*↑n-↑a))+↑k*(3094*↑(2*n+1:Nat))+
      (3094+↑k*(3094*(92*↑n-↑c))))=↑(2+k*(184*n+1):Nat)*3094 := by
  rw [show 3094+(↑k*(3094*(92*↑n-↑a))+↑k*(3094*↑(2*n+1:Nat))+
      (3094+↑k*(3094*(92*↑n-↑c))))=
      (↑(2:Nat):Int)*3094+((↑k*(3094*(92*↑n-↑a))+↑k*(3094*↑(2*n+1:Nat)))+
        ↑k*(3094*(92*↑n-↑c))) by omega,
    ←Int.mul_add,←Int.mul_add,←Int.mul_add 3094,←Int.mul_add 3094,
    Int.natCast_add 2 _,Int.natCast_mul k _,Int.add_mul,Int.mul_assoc,Int.mul_comm (↑(184*n+1:Nat))]
  congr 3
  omega

theorem balanced (u : List Stage) : ∀b, whole u (entry u (program u) b) := by
  induction u with
  | nil =>
    intro b d
    exact ⟨b,by simpa [entry,program,repair,pitch] using gate_flight d b⟩
  | cons s u ih =>
    intro b d
    obtain ⟨e,l⟩ := pages ih s b (2*s.data.length+1)
    refine ⟨!b,((gate_flight d b).next (((weights_flight b _ _).next l).next
      ((gate_flight e (!b)).next (weights_flight (!b) _ _)))).move ?_⟩
    rw [pitch]
    apply balance_distance
    have a := List.count_le_length (a:=true) (l:=s.data)
    cases b <;> simp [index] <;> omega

theorem offset (u : List Stage) : 0≤stations u := by
  induction u with
  | nil => exact Int.le_refl _
  | cons s u ih =>
    rw [stations]
    exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (by decide)) ih

end Rule30.LampStop.Octave.Lookup
