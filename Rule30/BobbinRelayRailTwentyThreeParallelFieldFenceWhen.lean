import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceFirst

/-!
Read a single local comparison at each tick. A first event identifies
the instruction that underflowed, and distinguishes the two possible
odd totals that caused the debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

theorem unique {y : Row} (p : First y i) (q : First y j) : i=j := by
  have a := p.1
  have b := q.1
  rcases (show i<j ∨ i=j ∨ j<i by omega) with l|l|l
  · have e := q.2.2 (i-12) (by omega)
    rw [Nat.sub_add_cancel p.1] at e
    exact False.elim (e p.2.1)
  · exact l
  have e := p.2.2 (j-12) (by omega)
  rw [Nat.sub_add_cancel q.1] at e
  exact False.elim (e q.2.1)

variable (a b : Bits) (f : Meter.Program) (c : Bool)
def date (j : Nat) := 540*j+if carries c a b j && a j && b j then 547 else 520

theorem prompt (j : Nat) (e : Meter.Safe a b f c j)
    (u : ¬Legal (Meter.value a b f c j) (f j) (out c a b j)) :
    First (row (Meter.tape a b f c)) (date a b c j) := by
  simp [Legal,out] at u
  obtain ⟨v,r,s⟩ := u
  have p : Meter.value a b f c j=0 := by omega
  have o : ∀x y z : Bool,sum x y z=true →
      ((x && y && z)=false ∧ x.toNat+y.toNat+z.toNat=1) ∨
      (x=true ∧ y=true ∧ z=true) := by decide
  rcases o _ _ _ r with ⟨w,m⟩ | ⟨m,l,k⟩
  · rw [date,w]
    exact timeOne a b f c j e p v m
  rw [date,m,l,k]
  exact timeThree a b f c j e p v m l k

theorem firstReport (t : Nat) :
    First (row (Meter.tape a b f c)) t ↔
    ∃j,Meter.Safe a b f c j ∧ ¬Legal (Meter.value a b f c j) (f j) (out c a b j) ∧
      t=date a b c j := by
  constructor
  · intro h
    have z : rings (row (Meter.tape a b f c)) :=
      ⟨t-12,by rw [Nat.sub_add_cancel h.1];exact h.2.1⟩
    obtain ⟨j,e,u⟩ := (signal a b f c).mp z
    exact ⟨j,e,u,unique h (prompt a b f c j e u)⟩
  rintro ⟨j,e,u,rfl⟩
  exact prompt a b f c j e u

theorem atGrid (j : Nat) : ∃k,date a b c j=27*k+7 := by
  unfold date
  split
  · exact ⟨20*j+20,by omega⟩
  exact ⟨20*j+19,by omega⟩

theorem onLine :
    (∃t z, 27*z+13*↑(t+12:Nat)=(-638:Int) ∧ Bad (row (Meter.tape a b f c)) t z) ↔
    rings (row (Meter.tape a b f c)) := by
  constructor
  · rintro ⟨t,z,o,l⟩
    exact ⟨t,by rw [show line (t+12)=z by unfold line;omega];exact l⟩
  intro g
  obtain ⟨j,h,l⟩ := (signal a b f c).mp g
  have p := prompt a b f c j h l
  obtain ⟨k,e⟩ := atGrid a b c j
  exact ⟨date a b c j-12,line (date a b c j),by unfold line;have := p.1;omega,p.2.1⟩

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
