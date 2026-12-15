import Rule30.CouplerBit

/-! Read a single cell on every tick. The receiver has no phase,
distance, timeout or expected arrival time as an input. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Repetition
variable {x : Row} {b : Int} {p k : Nat}

theorem downstream (h : Lower x b p) (n : Nat) : Lower x (b-41*↑n) (p+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem rhythm (u : Lower x b p) (t : Nat) (v : ∀ i<t, ¬hit (run x i) b) :
    Lower (run x t) b (p+t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    rw [←Nat.add_assoc]
    exact (ih (fun r l => v r (by omega))).next (v t (by omega))

theorem repeats (h : Lower x b p) (q : Off x b) (n : Nat) :
    ¬Failed (run x) (b-41*↑n) := by
  have atTime (t : Nat) := (rhythm (downstream h n) t (fun r _ => q n r)).current
  rintro ⟨t,r⟩
  apply r
  rw [atTime,atTime,clock,clock,show (p+n+(t+13))%13=(p+n+t)%13 by omega]

theorem missing (h : Lower x b p) (a : First x b k) (f : Pulse (run x k) b)
    (l : 12≤k) (e : (p+k)%13=11) : Broken (run x) b (k+1) := by
  have atTime (t : Nat) (v : t≤k) :=
    (rhythm h t (fun r m => a.2 r (by omega))).current
  refine ⟨by omega,?_,?_,?_⟩
  · rw [atTime _ (by omega),clock,show (p+(k+1-13))%13=12 by omega]
    decide
  · have z := f.1 1
    rw [Int.natCast_one] at z
    rw [run,step,z,f.now.1,f.now.2]
    decide
  intro t r
  rw [atTime _ (by omega),atTime _ (by omega),clock,clock,
    show (p+(t+13))%13=(p+t)%13 by omega]

theorem Panel.breaks (h : Panel x b) (a : x (b+31)=false) (n : Nat) :
    Broken (run x) (b-41*↑n) (72+129*n+1) :=
  missing (downstream h.1 n) (h.send a n).1 (h.send a n).2 (by omega) (by omega)

theorem Panel.correct (h : Panel x b) (n : Nat) :
    Failed (run x) (b-41*↑n) ↔ x (b+31)=false := by
  constructor
  · intro r
    cases a : x (b+31) with
    | false => rfl
    | true => exact False.elim (repeats h.1 (h.block a).1 n r)
  exact fun a => (h.breaks a n).fails

theorem origin (n : Nat) (v : Bool) :
    Failed (run (install (41*↑n) v)) 0 ↔ v=false := by
  have a := (panel (41*↑n) v).correct n
  rw [Int.sub_self,contact] at a
  exact a

end Rule30.Coupler
