import Rule30.FourLogic

/-!
The third input can be set on a newly written higher cell at a
fixed date. The whole row then agrees with the corresponding
changed high input, including in the presence of both low edits.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits borrow)
open Forward (put)
open Forward.Cert (edited edit)
open Diagonal.Packets.Ground (right)

namespace Cert
def distance (u y : Bool) := 552-beginAt u y
def beforeSteps (u y : Bool) :=
  List.replicate ((distance u y-3)/3) true ++ [false,false]
def steps (u y : Bool) := List.replicate (distance u y/3) true
def full (a b c u y : Bool) := evolve (wide a b c) (distance u y)

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1024

theorem times (u y : Bool) :
    elapsed (steps u y)=distance u y ∧
    elapsed (beforeSteps u y)=distance u y-1 := by decide +revert +kernel

theorem before (b c u y : Bool) :
    let z := evolve (word b c) (distance u y-1)
    checkSteps z 120 504 (word b c) (beforeSteps u y)=true ∧
      z.testBit 119=(!b) := by decide +revert +kernel

theorem keep (a b c u y : Bool) :
    checkSteps (full a b c u y) 620 1004 (wide a b c) (steps u y)=true := by
  decide +revert +kernel

theorem compare (a b c u y d : Bool) :
    agree 620 (edit (full a b c u y) 619 d) (full a d c u y)=true := by
  decide +revert +kernel
end Cert

def target (k : Nat) := addr k+↑(clock k)+552
def supply (u v : Bool) (p : Digits) (w : Bool) (k : Nat) :=
  run (changed u v p w) (clock k+444)

open Cert (distance)

theorem range (u y : Bool) :
    108≤beginAt u y ∧ beginAt u y≤351 ∧
    distance u y+beginAt u y=552 ∧ distance u y≤237 := by
  cases u <;> cases y <;> decide

theorem fresh (u v : Bool) (p : Digits) (w : Bool) (k : Nat) :
    right (changed u v p w) (clock k+443) (addr k+108)=(!(p k)) ∧
    supply u v p w k (target k)=p k := by
  let y := select u v w
  have g := window (corrected_orbit u v p w k)
  simp only [Nat.zero_add] at g
  have z := Cert.before (p k) (borrow p true k) u y
  have a := sound g z.1 119 (by decide)
  have h := range u y
  rw [(Cert.times u y).2,← run_add,
    show time u (select u v w) k-108+(distance u y-1)=clock k+443 by
      change time u y k-108+_=_
      unfold time;omega,
    show index u (select u v w) k-500+↑(distance u y-1:Nat)+↑(119:Nat)=
      addr k+108+↑(clock k+443:Nat) by
      change index u y k-500+_+_=_
      unfold index addr time;omega] at a
  have b := after_choice u v p w k 0 (by decide)
  rw [response,right,show clock k+date 0-108=clock k+444 by rw [date,if_pos rfl];omega,
    show addr k+108+↑(clock k+444:Nat)=target k by unfold target;omega] at b
  exact ⟨a.symm.trans z.2,by simpa [supply] using b⟩

theorem full_frame (u v : Bool) (p : Digits) (w : Bool) (k : Nat) :
    Has (supply u v p w k) (target k-619) 620
      (Cert.full (p (1+k)) (p k) (borrow p true k) u (select u v w)) := by
  let y := select u v w
  have h := corrected_orbit u v p w k
  have a : Has (run (changed u v p w) (time u y k-108)) (index u y k-1000) 500
      (code (p (1+k))) := h.tape 1
  have z := a.append (m:=504) (b:=Cert.word (p k) (borrow p true k))
    (by rw [show index u y k-1000+↑(500:Nat)=index u y k-500 by omega]
        simpa only [Nat.zero_add] using window h)
  have e := sound z (Cert.keep _ _ _ u y)
  have g := range u y
  rw [(Cert.times u y).1,← run_add,
    show time u y k-108+distance u y=clock k+444 by unfold time;omega,
    show index u y k-1000+↑(distance u y)=target k-619 by
      unfold index target time addr;omega] at e
  exact e

private theorem held_left (u v : Bool) (p : Digits) (w : Bool)
    (k l i : Nat) (hi : i<500) :
    run (changed u v p w) (time u (select u v w) k-108)
      (index u (select u v w) k-500*(↑l+1)+i)=(code (p (l+k))).testBit i :=
  ((corrected_orbit u v p w k).tape l i hi).symm

theorem input (u v : Bool) (p : Digits) (w : Bool) (k : Nat) (b : Bool) :
    put (supply u v p w k) (target k) b=supply u v (Twice.alter p k b) w k := by
  have a := full_frame u v (Twice.alter p k b) w k
  rw [Twice.borrow_at,show Twice.alter p k b (1+k)=p (1+k) by simp [Twice.alter],
      show Twice.alter p k b k=b by simp [Twice.alter]] at a
  have z := (edited (full_frame u v p w k) 619 b).replace (Nat.le_refl _)
    (Cert.compare _ _ _ _ _ b)
  rw [show target k-619+↑(619:Nat)=target k by omega] at z
  funext j
  by_cases inside : target k-619≤j ∧ j≤target k
  · let i := (j-(target k-619)).toNat
    have e := (z i (by unfold i;omega)).symm.trans (a i (by unfold i;omega))
    rwa [show target k-619+↑i=j by unfold i;omega] at e
  rw [put,if_neg (by omega),supply,supply]
  by_cases upper : target k<j
  · apply light_cone
    intro i lo _
    rw [changed,changed,put,put]
    by_cases eq : i= -17
    · rw [if_pos eq,if_pos eq]
    rw [if_neg eq,if_neg eq]
    apply light_cone
    intro l lt _
    rw [load_high,put,if_neg (by unfold target at upper;omega)]
  let y := select u v w
  have g := range u y
  rw [show clock k+444=time u y k-108+distance u y by unfold time;omega,run_add,run_add]
  apply light_cone
  intro i _ hi
  have bound : i<index u y k-500 := by
    unfold target addr at inside upper
    unfold index time;omega
  obtain ⟨l,q,lt,e⟩ := locate (i-index u y k-452) (by omega)
  have nonzero : l+k≠k := by unfold edge at e;omega
  rw [show i=index u y k-500*(↑l+1)+q by unfold edge at e;omega,
    show y=select u v w by rfl,held_left _ _ _ _ _ _ _ lt,held_left _ _ _ _ _ _ _ lt,
    Twice.alter,if_neg nonzero]

end Rule30.Four
