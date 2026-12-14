import Rule30.CompassRaceRing

/-!
Three stationary gates. The deepest observed contact distinguishes
a one, a zero, and an empty tape. Even an arbitrary run of zeros is
recognized one cell at a time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open Queue (Panel install body stop)
open CTS (Program)

def three : List Nat := [1,3,7]

def encode : Option Bool → Nat
  | some true => 1
  | some false => 3
  | none => 7

def queue (x : Row) (r : Int) (u : Nat) (b : Option Bool) :=
  Contest gate x r (-2) u three (encode b)

theorem range : ∀ n∈three, 0<n ∧ n<2^3 := by
  simp only [three,List.mem_cons,List.not_mem_nil,or_false]
  intro n h
  omega

theorem present (b : Option Bool) : encode b∈three := by
  cases b with
  | none => decide
  | some c => cases c <;> decide

theorem injective {b c : Option Bool} (a : encode b=encode c) : b=c := by
  rcases b with _|(_|_) <;> rcases c with _|(_|_) <;> first | rfl | contradiction

theorem time (w : Word) :
    body w+1+encode w.head?=2^3*(2*(body w.tail/2)+1) := by
  cases w with
  | nil => decide
  | cons b w =>
    have h := Queue.twice w
    rw [body,List.head?_cons,List.tail_cons]
    cases b <;> simp only [encode,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem queueWin (p : Program) (j : Nat) (w : Word) :
    let x := install p j w
    let u := unit (Queue.panel p) j
    queue x (stop p) u w.head? ∧ Ready x (-2) u three (u*(encode w.head?+8)) := by
  dsimp only [queue]
  rw [starts (queueGate p j w)]
  have s : Signal (Queue.panel p) (install p j w) (2^j*(body w+1)) := by
    rw [←Queue.formula]
    exact stream _ _
  exact wins s range (present _) (time w)

theorem queueOnly (p : Program) (j : Nat) (w : Word) (b : Option Bool) :
    queue (install p j w) (stop p) (unit (Queue.panel p) j) b ↔ b=w.head? := by
  constructor
  · intro h
    have f := starts (queueGate p j w) (-2) (unit (Queue.panel p) j) three
    exact injective (determined ((f _).mp h) ((f _).mp (queueWin ..).1))
  rintro rfl
  exact (queueWin ..).1

def queuePop (x : Row) (r : Int) (P j : Nat) (b : Option Bool) (t : Nat) :=
  queue x r (P*2^j) b ∧ t=Queue.skip j (b.getD false)

theorem queuePopExact (p : Program) (j : Nat) (w : Word) (b : Option Bool) (t : Nat) :
    queuePop (install p j w) (stop p) (Queue.panel p).P j b t ↔
      (Queue.panel p).Pop (install p j w) j b t := by
  have given : (Queue.panel p).Pop (install p j w) j w.head?
      (Queue.skip j (w.head?.getD false)) := by
    cases w with
    | nil => exact Queue.Panel.endMark ..
    | cons c w => exact Queue.Panel.symbol ..
  rw [queuePop,←unit,queueOnly]
  constructor
  · rintro ⟨rfl,rfl⟩;exact given
  intro h
  obtain ⟨_,rfl,e⟩ := Queue.Panel.uniquePop _ h given
  exact ⟨rfl,e⟩

theorem queueInTime (p : Program) (j : Nat) (b : Bool) (w : Word) :
    let q := Queue.panel p
    Ready (install p j (b::w)) (-2) (unit q j) three
      (q.P*Queue.skip j b+unit q (j+3)) := by
  have h := (queueWin p j (b::w)).2
  have e : 2^j*encode (b::w).head?=Queue.skip j b := by
    cases b <;> simp [encode,Queue.skip,Nat.pow_succ] <;> omega
  rw [unit,Nat.mul_add,Nat.mul_assoc,e,Nat.mul_assoc _ _ 8,show (8:Nat)=2^3 by decide,
    ←Nat.pow_add] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Race
