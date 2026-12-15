import Rule30.TwoFiveJointBranch
import Rule30.DoubleTapeCascadeSwitch

/-!
A raw zero-wire intervention has the same downstream arithmetic
and stationary answer as the opposite geometric case. Neither the
later five-state program nor the upper base-four digits are reset.
-/
namespace Rule30.Two.Feedback.Five.Joint
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Rotor.Front.Pair.Compass.DoubleTape.Direction
open Direction.Cascade (mirrored)
open Ruler (frame)

def wire (k m : Nat) (d : Device) := 200+↑(test k m)+distance k m d

def alteredRow (k a m n : Nat) (d : Device) : Row := fun i =>
  intervention k a m n d (i+↑(test k m)+distance k m d)

def closing (z : Row) (k : Nat) :=
  Transfer.value (frame z 11)+4*mirrored (Cascade.closing (frame z 19) 166 k) k

variable {x y : Row} {k a m n : Nat}

theorem altered_eq (k a m n : Nat) (d : Device) :
    alteredRow k a m n d=edit (core k a m n d) k m := by
  funext i
  simpa only [run,frame,Int.ofNat_zero,Int.add_zero] using
    FromRay.physical_after (core k a m n d) (Transfer.floorRay k) (time k m) d
      (test k m) 200 0 i

theorem low_after (f : Live x k a n) (g : Live y k a (other m n)) (le : m≤n)
    (e : ∀ i<201, x i=y i) :
    let z := edit x k m
    let w := frame y (start k m)
    second (frame z 11)=second (frame w 5922) ∧
    closing z k=Transfer.closing w k := by
  have b := branch f g le e
  let z := edit x k m
  let w := frame y (start k m)
  have low (i : Int) (hi : i<170) : frame z 19 i=frame w 5930 i := by
    rw [show 19=11+8 by decide,show 5930=5922+8 by decide,Ruler.add z,Ruler.add w]
    apply light_cone
    intro j _ top
    exact b j (by omega)
  obtain ⟨_,_,_,_,_,_,guard,train⟩ := Transfer.Active.foreground g (larger m n)
  rw [length] at guard train
  have tr : Cascade.Train (frame z 19) 166 (digits k a) :=
    train.copy (fun _ _ hi => low _ (by omega)) ((low _ (by decide)).trans guard)
  have u := tr.correct.2.2
  have v := train.correct.2.2
  rw [tr.correct.2.1,low 166 (by decide),length] at u
  rw [train.correct.2.1,length] at v
  have upper : Cascade.closing (frame z 19) 166 k=Cascade.closing (frame w 5930) 166 k :=
    Nat.add_right_cancel (u.trans v.symm)
  dsimp only
  constructor
  · rw [second,second,b 185 (by decide),b 184 (by decide)]
  change closing z k=Transfer.closing w k
  rw [closing,Transfer.closing,upper]
  have r : Transfer.value (frame z 11)=Transfer.value (frame w 5922) := by
    unfold Transfer.value z w
    rw [b 183 (by decide),b 182 (by decide)]
  rw [r]

theorem changed_arithmetic (d : Device) (small : a<4^(k+1)) (le : m≤n) :
    let z := alteredRow k a m n d
    let hit := decide (m=n)
    let q := (!hit)
    second (frame z 11)=1-q.toNat ∧
    mirrored (closing z k) (k+1)+q.toNat=
      a+4^(k+1)*(q && decide (a=0)).toNat := by
  have x := live k a m n d
  have y := live k a m (other m n) d
  have w := low_after x y le (same k a m n (other m n) d)
  have r := (add y small (larger m n)).2.2.1
  have s := subtract y small (larger m n)
  dsimp only
  rw [altered_eq,w.1,w.2,r,← reverse m n,s.1,s.2,flag]
  exact ⟨rfl,rfl⟩

/-- All arithmetic and readout claims refer to one geometric input
    and one alteration at a single site on the actual test row. -/
theorem shared (small : a<4^(k+1)) (le : m≤n) :
    let x := board k a m n accept
    let u := test k m
    let j := wire k m accept
    let z := intervention k a m n accept
    let h := decide (m=n)
    run x u j=h ∧
    (∀ i, z i≠run x u i ↔ i=j) ∧
    (∀ t, detector.fires (run x t) ↔ t=date k m ∧ m=n ∧ a=0) ∧
    (∀ t, detector.fires (run z t) ↔ u+t=date k m ∧ m<n ∧ a=0) ∧
    mirrored (Transfer.closing (front k a m n accept (start k m)) k) (k+1)+h.toNat=
      a+4^(k+1)*(h && decide (a=0)).toNat ∧
    mirrored (closing (alteredRow k a m n accept) k) (k+1)+(!h).toNat=
      a+4^(k+1)*((!h) && decide (a=0)).toNat := by
  have r := arithmetic m accept small le
  refine ⟨?_,fun _ => Recurrent.toggle_one ..,alarm small le,alternative small le,
    r.2.2.2.1,(changed_arithmetic accept small le).2⟩
  change front k a m n accept (test k m) 200=_
  rw [physical,test,Ruler.add]
  exact (add (live k a m n accept) small le).2.1

end Rule30.Two.Feedback.Five.Joint
