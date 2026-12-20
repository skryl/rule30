import Rule30.HiddenFollowCountdownBeat

/-!
A stationary ten-cell detector for an arbitrary countdown on a
common periodic stock. There is no activation window. In the
no-pulse case every tick is silent. Upon the first hit its first
actual cell is the register that continues into the next section.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile
open Ruler (frame)

def detector (j : Int) : Detector where
  start := j-161
  pattern := List.ofFn fun i : Fin 10 => (343:Nat).testBit i.val
  nonempty := by intro h;have e := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at e;omega

def time (k : Nat) := 2388*k+514

variable {x : Row} {j : Int} {k i : Nat}

theorem fires (x : Row) (j : Int) : (detector j).fires x ↔ mark x (j-161) := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i,by rw [List.length_ofFn];omega⟩
  intro h i
  exact h i.val i.isLt

theorem Counter.reduce (h : Counter x j k) (l : i≤k) :
    Counter (run x (2388*i)) j (k-i) := by
  induction i with
  | zero => simpa [run]
  | succ i ih =>
    have q := ih (by omega)
    rw [show k-i=k-(i+1)+1 by omega] at q
    rw [show 2388*(i+1)=2388*i+2388 by omega,run_add]
    exact next q

theorem Counter.first (h : Counter x j k) :
    (detector j).fires (run x (time k)) ∧ ∀t<time k, ¬(detector j).fires (run x t) := by
  induction k generalizing x with
  | zero =>
    have z := now h
    exact ⟨(fires _ _).mpr z.2,fun t l b => z.1 _ l ((fires _ _).mp b)⟩
  | succ k ih =>
    obtain ⟨g,e⟩ := ih (next h)
    rw [show time (k+1)=2388+time k by unfold time;omega,run_add]
    refine ⟨g,fun t l => ?_⟩
    by_cases b : t<2388
    · exact fun u => pending h t b ((fires _ _).mp u)
    have v := e (t-2388) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega)] at v

theorem Idle.never (h : Idle x j) (t : Nat) : ¬(detector j).fires (run x t) := by
  have s (n : Nat) : Idle (run x (2388*n)) j := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [show 2388*(n+1)=2388*n+2388 by omega,run_add]
      exact ih.next
  have z := (s (t/2388)).quiet (t%2388) (by omega)
  rw [←run_add,show 2388*(t/2388)+t%2388=t by omega] at z
  exact mt (fires _ _).mp z

theorem Counter.live (h : Counter x j k) :
    Tap.Ready (run x (time k)) (j-680) true := by
  have q := h.reduce (i:=k) (by omega)
  rw [Nat.sub_self] at q
  have v := q.2.2.1
  rw [Nat.mul_zero,Ruler.origin] at v
  have g := (q.1.arrive v).physical
  rw [show Tap.start State.base+1=514 by rfl,
      show j-↑(span true)+↑(514:Nat)=j-680 by rw [show span true=1194 by rfl];omega,
      ←run_add] at g
  exact g

theorem Counter.samples (h : Counter x j k) (l : i≤k) :
    run x (time i) (j-161)=decide (i=k) := by
  by_cases b : i=k
  · rw [b,decide_eq_true rfl,show j-161=j-680+519 by omega]
    exact h.live.raw
  have q := h.reduce l
  have r := q.1.wait (t:=514) (q:=518) (fun s u => q.2.1 s (by omega)) rfl
  have z := r.head 519 (by decide)
  rw [frame,←run_add,show j-↑(span true)+↑(519:Nat)+↑(514:Nat)=j-161 by
    rw [show span true=1194 by rfl];omega] at z
  rw [decide_eq_false b]
  exact z.trans (by decide +kernel)

theorem Counter.continues (h : Counter x j k) (m : Nat) :
    run x (time k+1776*m) (j-161-612*↑m)=true := by
  rw [run_add,show j-161-612*↑m=j-680+519-612*↑m by omega]
  exact h.live.read m

theorem Counter.causal (h : Counter x j k) (b : Bool) (m : Nat) :
    run (Relay.put (run x (time k)) (j-161) b) (1776*m) (j-161-612*↑m)=b := by
  rw [show j-161=j-680+519 by omega]
  exact (h.live.write b).read m

end Rule30.HiddenFollow.Phase.Countdown
