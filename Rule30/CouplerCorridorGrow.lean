import Rule30.CouplerCorridorChain
import Rule30.CompassQueueFlareKeyInstall

/-! Make an unbounded number of genuinely fresh resting entrances.
Only the non-opening profile 2 is prescribed, and only through its
first seventeen bits. All eastern data on the moving upper ray are
preserved. -/
namespace Rule30.Coupler.Corridor
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend
open Queue.Flare.Resend.Rise
open Center.Reverse (word)
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x : Row} {D k t : Nat}

open Key (Index Profile label correction)
open Center.Reverse (short)
open Center (word_bit)
open Quick.Seven.Library.Steer.Back (repair restore)

def length (D : Nat) := 33*D+2
def edge (D : Nat) : Int := 286*↑D+64
def splice (D : Nat) : Int := edge D+17-↑(length D)
def goal (x : Row) (D : Nat) : Row := fun i =>
  if i<edge D then bit (37+(i-edge D))
  else if i<edge D+17 then (label 2).testBit (i-edge D).toNat
  else run x (length D) i

def grow (x : Row) (D : Nat) : Row :=
  repair x (length D) (edge D+16) (goal x D)

theorem reaches (x : Row) (D : Nat) :
    run (grow x D) (length D)=goal x D ∧
    ∀ u≤length D, ∀ i>edge D+16-↑(length D)+↑u,run (grow x D) u i=run x u i := by
  apply restore
  intro i hi
  rw [goal,if_neg (by omega),if_neg (by omega)]

theorem keeps (x : Row) (D t : Nat) (i : Int) (l : splice D+↑t≤i) :
    run (grow x D) t i=run x t i := by
  induction t generalizing i with
  | zero => exact (reaches x D).2 0 (by omega) i (by unfold splice at l;omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem target (x : Row) (D : Nat) :
    Profile (run (grow x D) (length D)) (edge D) 2 := by
  rw [(reaches ..).1]
  constructor
  · intro i hi
    rw [goal,if_pos hi];rfl
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<17
  · rw [word_bit _ _ g,goal,if_neg (by omega),if_pos (by omega),
      show (edge D+↑i-edge D).toNat=i by omega]
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  have s : label 2<2^17 := by decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s f)]

theorem growth (x : Row) (D t : Nat) (l : t≤length D) :
    ∃ a j,Profile (run (grow x D) t) a j ∧ 3*a=140+26*↑t+correction j := by
  have z : Profile (run (run (grow x D) t) (length D-t)) (edge D) 2 := by
    rw [←run_add,Nat.add_sub_of_le l]
    exact target ..
  obtain ⟨a,j,g,e⟩ := Key.displacement z
  rw [show correction 2=0 by decide] at e
  refine ⟨a,j,g,?_⟩
  unfold length edge at *
  omega

theorem defect (x : Row) (D : Nat) :
    Rim.Boundary (grow x D) 43 ∨ Rim.Boundary (grow x D) 51 := by
  obtain ⟨a,j,p,e⟩ := growth x D 0 (Nat.zero_le _)
  have v : a=43 ∨ a=51 := by unfold correction at e;repeat' first | split at e | omega
  rcases v with rfl|rfl
  · exact .inl (Key.boundary p)
  exact .inr (Key.boundary p)

theorem noKey (x : Row) (D t : Nat) (l : t≤length D) :
    ¬Key.event (run (grow x D) t) := by
  have z : Profile (run (run (grow x D) t) (length D-t)) (edge D) 2 := by
    rw [←run_add,Nat.add_sub_of_le l]
    exact target ..
  have p : ∃ a j,Profile (run (grow x D) t) a j ∧ 2≤j.val := by
    by_cases f : t=length D
    · rw [f];exact ⟨_,_,target ..,by decide⟩
    obtain ⟨a,j,q,_,_,h⟩ := Key.past z
    exact ⟨a,j,q,h (by omega)⟩
  obtain ⟨a,j,q,h⟩ := p
  rintro ⟨n,b,r⟩
  have v := q.2
  rw [Rim.unique (Key.boundary q) (Key.boundary r),r.2] at v
  have m := Key.excluded j h
  cases b
  · exact m.1 v.symm
  exact m.2 v.symm

end Rule30.Coupler.Corridor
