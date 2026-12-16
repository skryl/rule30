import Rule30.CouplerCellRepeat

/-! Exact right-half formulation of indefinite reload. No periodicity
condition is placed on any of the unknown columns. -/
namespace Rule30.Coupler.Wicket.Cell.Drive
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

abbrev Half := Nat → Bool

def update (t : Nat) (y : Half) : Half
  | 0 => localRule (east t) (y 0) (y 1)
  | j+1 => localRule (y j) (y (j+1)) (y (j+2))

def evolve (y : Half) : Nat → Half
  | 0 => y
  | t+1 => update t (evolve y t)

def tail (x : Row) (a : Int) : Half := fun j => x (a+10+↑j)
def supply (y : Half) := ∀j,evolve y (22*j) 0=false
def asleep (x : Row) (a : Int) := ∀j,run x (22*j) (a+10)=false

theorem couple (h : Loaded x a) (s : Sleep x a k) (l : t≤22*k) :
    tail (run x t) a=evolve (tail x a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,evolve,←ih (by omega)]
    funext j
    cases j with
    | zero =>
      simp only [tail,Int.natCast_zero,Int.add_zero,update,step,Int.natCast_one,
        show a+10-1=a+9 by omega,(pair h s (t:=t) (by omega)).2]
    | succ j =>
      simp only [tail,step,update]
      congr 2 <;> omega

theorem reduced (h : Loaded x a) : asleep x a ↔ supply (tail x a) := by
  have g (j : Nat) (s : Sleep x a j) :
      run x (22*j) (a+10)=evolve (tail x a) (22*j) 0 := by
    rw [←couple h s (by omega),tail,Int.natCast_zero,Int.add_zero]
  constructor
  · intro e j
    exact (g j (fun i _ => e i)).symm.trans (e j)
  intro e j
  induction j using Nat.strongRecOn with
  | ind j ih => exact (g j ih).trans (e j)

theorem aligned (h : Loaded x a) (s : supply (tail x a)) (j : Nat) :
    tail (run x j) a=evolve (tail x a) j :=
  couple h (k:=j) (fun i _ => (reduced h).mpr s i) (by omega)

theorem periodic (h : Loaded x a) (z : x (a+10)=false)
    (e : ∀t,run x (t+22) (a+10)=run x t (a+10)) :
    profile x a∈candidates ∧ asleep x a := by
  have s : asleep x a := by
    intro j
    induction j with
    | zero => exact z
    | succ j ih => rw [Nat.mul_succ,e,ih]
  refine ⟨twice h (fun j _ => s j) ?_,s⟩
  have r (t : Nat) : trace (run x 22) a t=trace x a t := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [trace,ih,←run_add,Nat.add_comm 22 t,e]
  exact r 22

def implant (a : Int) (y : Half) : Row := fun i =>
  if i<a then bit (2+(i-a)) else
  if i<a+10 then (0x1aa:Nat).testBit (i-a).toNat else y (i-(a+10)).toNat

theorem fit (a : Int) (y : Half) :
    Loaded (implant a y) a ∧ tail (implant a y) a=y := by
  refine ⟨⟨fun i e => by rw [implant,if_pos e],?_⟩,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases b : j<10
    · rw [word_bit _ _ b,implant,if_neg (by omega),if_pos (by omega),
        show (a+↑j-a).toNat=j by omega]
    have s := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤j)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) s),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x1aa<2^10) s)]
  funext j
  rw [tail,implant,if_neg (by omega),if_neg (by omega),show (a+10+↑j-(a+10)).toNat=j by omega]

theorem existence (a : Int) :
    (∃x,Loaded x a ∧ asleep x a) ↔ ∃y,supply y := by
  constructor
  · rintro ⟨x,h,s⟩
    exact ⟨_,(reduced h).mp s⟩
  rintro ⟨y,s⟩
  obtain ⟨h,e⟩ := fit a y
  exact ⟨_,h,(reduced h).mpr (by rw [e];exact s)⟩

end Rule30.Coupler.Wicket.Cell.Drive
