import Rule30.TwoRenewalLatch
import Rule30.TwoReachDwellTail
import Rule30.TwoReachRaceStation

/-!
A finite renewal prefix followed by rotation background. There is
no later pulse on the idle tail. The explicit radius counts every
literal, with no simulation of the joint orbit to set the cutoff.
-/
namespace Rule30.Two.Renewal
open Feedback.Five (Device State packet Held)
open Feedback.Five.Dwell (profile)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once
open Feedback.Control
open Recurrent (frame)
open Reach.First.Resident (reach)

def seed (f g : Signal) (n : Nat) : Row := fun i =>
  if i<0 then Dense.load (machine f g n).tape profile i
  else if i<8 then (packet 4).testBit i.toNat else false

theorem live (f g : Signal) (n : Nat) : (machine f g n).Live (seed f g n) profile 4 := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i l
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def size (n : Nat) := reach (939+844*n)
def install (f g : Signal) (n : Nat) : Encoding :=
  Feedback.patch Feedback.period (fun _ => -↑(size n)) (fun _ => size n+8)
    (fun _ => seed f g n)

theorem exact_row (f g : Signal) (n : Nat) : (install f g n).row []=seed f g n := by
  apply Feedback.patched
  · intro i hi
    change i< -↑(size n) at hi
    have e : 939+844*n≤size n := by unfold size reach;omega
    have h := Feedback.Five.Dwell.prefix_tail (machine f g n).safe
    rw [show (machine f g n).tape.length=4*n from turns _ _ _] at h
    rw [seed,if_pos (by omega),h i (by omega),profile,
      if_pos (by omega),Recurrent.ground,if_pos (by omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,size,reach]
    congr 1
    unfold size reach at hi
    omega
  intro i hi
  change -↑(size n)+↑(size n+8:Nat)≤i at hi
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem support (f g : Signal) (n : Nat) :
    ((install f g n).data []).length=size n+8 ∧ size n+8≤13365+844*n := by
  constructor
  · simp only [install,Feedback.patch,List.length_ofFn]
  unfold size reach
  omega

theorem released (f g : Signal) (n k : Nat) :
    (rest k).Live (frame (seed f g n) (4*n)) profile (level (won f g n) true) := by
  have a := (machine f g n).run (live f g n)
  rw [result,show (machine f g n).tape.length=4*n from turns _ _ _] at a
  refine ⟨?_,a.data⟩
  rw [rest_codes]
  exact a.base.trans (Feedback.Five.Dwell.rotations _).symm

theorem silence (f g : Signal) (n t : Nat) (h : 52*n≤t) : ¬pulse (seed f g n) t := by
  intro p
  let u := t-52*n
  apply quiet (released f g n (u+1))
  refine ⟨u,?_,?_⟩
  · rw [Device.cost,rest_codes,List.length_replicate]
    omega
  apply (Marker.Kind.first.advance _ _ _).mp
  rw [show 13*(4*n)+u=t by unfold u;omega]
  exact p

theorem bounded (f g : Signal) (n t : Nat) :
    pulse ((install f g n).row []) t ↔ ∃ i, i<n ∧ t=52*i+26 ∧ First f g i := by
  rw [exact_row]
  by_cases e : t<52*n
  · rw [watch (live f g n) e]
    exact ⟨fun ⟨i,d,h⟩ => ⟨i,by omega,d,h⟩,fun ⟨i,_,d,h⟩ => ⟨i,d,h⟩⟩
  exact iff_of_false (silence f g n t (by omega)) (by rintro ⟨i,l,d,_⟩;omega)

def budget (x y p q : Nat) := max x y+p*q

theorem periodic {f g : Signal} {x y p q : Nat} (a : Repeats f x p) (b : Repeats g y q)
    (t : Nat) :
    pulse ((install f g (budget x y p q)).row []) t ↔ ∃ i, t=52*i+26 ∧ First f g i := by
  rw [bounded]
  exact ⟨fun ⟨i,_,d,h⟩ => ⟨i,d,h⟩,fun ⟨i,d,h⟩ => ⟨i,a.bound b h,d,h⟩⟩

theorem terminal (f g : Signal) (n : Nat) :
    (machine f g n).action 4=0 ↔ ∃ i, i<n ∧ First f g i := by
  rw [result,show ∀ b, level b true=0 ↔ b=true by decide,won_iff]
  constructor
  · rintro ⟨i,l,h⟩
    obtain ⟨k,c,r⟩ := earliest h
    exact ⟨k,by omega,r⟩
  exact fun ⟨i,l,h⟩ => ⟨i,l,h.1⟩

def fixed (f g : Signal) (n : Nat) := Reach.Race.Station.encode (machine f g n) 4
def date (n : Nat) := 13*(2049*(4*n+106))+4

theorem alarm (f g : Signal) (n t : Nat) :
    Feedback.Five.detector.fires (run ((fixed f g n).row []) t) ↔
      t=date n ∧ ∃ i, i<n ∧ First f g i := by
  rw [fixed,Reach.Race.Station.built,Device.pulse,terminal]
  have e : (machine f g n).date=date n := by
    unfold Device.date Device.delay Device.turns date
    rw [turns];omega
  rw [e]

end Rule30.Two.Renewal
