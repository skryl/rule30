import Rule30.TwoFiveVelocityRestore

/-! The two arrival profiles are physically distinguishable in
the cell immediately after the shared nineteen-bit signature.
This extra bit survives the signed write. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (prepared Timer)
open Packet Plan.Packed
open Ruler (frame)

private def profile (k s : Nat) :=
  join 1 29 430556879 (join 1 25 Form.left.word (join 1 6 (Form.left.group.word k) s))

private theorem east (k : Fin 11) (s : Fin 8) :
    Packet.agree 3 (Packet.evolve (profile k.val s.val) 30) 4=true := by
  decide +revert

private theorem observed {y : Row} (a : Lane .left y 6560 (-7520)) :
    frame y 30 (-7548)=false ∧ frame y 30 (-7547)=true := by
  obtain ⟨k,hk,c⟩ := a.2.1.2
  have low : Has y (-7549) 29 430556879 := by
    have tab (j : Fin 29) : (430556879:Nat).testBit j.val=stock 0 (-29+j.val) := by
      decide +revert +kernel
    intro i hi
    rw [a.early _ (by omega),tab ⟨i,hi⟩,stock,stock]
    apply bit.same
    dsimp
    omega
  have b : Has y (-7520) 25 Form.left.word := fun i hi => (a.2.1.1 i hi).symm
  have d : Has y (-7495) 6 (Form.left.group.word k) := fun i hi => (c i hi).symm
  let s := Center.Reverse.word y (-7489) 3
  have hs : s<8 := Center.Reverse.short ..
  have e : Has y (-7489) 3 s := fun _ hi => Center.word_bit _ _ hi
  have raw : Has y (-7549) 63 (profile k s) := low.append (b.append (d.append e))
  have f := (raw.after (m:=3) 30 (by decide)).replace (Nat.le_refl _)
    (east ⟨k,hk⟩ ⟨s,hs⟩)
  exact ⟨(f 1 (by decide)).symm,(f 2 (by decide)).symm⟩

variable {x : Row} {p u v : Bool} {n : Nat}

theorem Tap.more (a : Tap x p u v) (r : Record 0 x) :
    strike x 0 203=false ∧ strike x 0 204=true := by
  have h := observed (r.noKick.left 160).1
  rw [strike,Nat.mul_zero,Nat.zero_add,a.high _ 203 (by decide),a.high _ 204 (by decide)]
  rw [←Ruler.add] at h
  exact h

structure Sense (x : Row) (p u v q : Bool) : Prop where
  fit : Has x 184 19 (word p u v)
  signal : x 203=q
  extra : q=false → x 204=true

private theorem positive (h : Timer x 0 p u v) :
    Sense (frame x 5910) p u v true := by
  let y := Direction.fill x p u v
  have eq (i : Int) (hi : 184≤i) : y i=x i := if_neg (by omega)
  have z : Direction.Loaded y 0 p u v := by
    refine ⟨h.1.copy (fun _ hi => eq _ (by omega)),?_⟩
    intro j hi
    by_cases lt : j<184
    · exact if_pos lt
    exact (eq j (by omega)).trans (h.2 j (by omega) hi)
  have f := z.interface (Nat.zero_le _)
  have data (i : Nat) (hi : i<20) :
      frame x 5910 (184+i)=(Direction.gateWord p u v true).testBit i :=
    (Ruler.same eq 5910 _ (by omega)).symm.trans (f _ hi)
  have tail (a b c : Bool) : (Direction.gateWord a b c true).testBit 19=true := by
    decide +revert +kernel
  have tab (a b c : Bool) (i : Fin 19) :
      (word a b c).testBit i.val=(Direction.gateWord a b c true).testBit i.val := by
    decide +revert +kernel
  exact ⟨fun i hi => (tab p u v ⟨i,hi⟩).trans (data i (by omega)).symm,
    (data 19 (by decide)).trans (tail ..),fun h => by contradiction⟩

theorem Tap.sense (a : Tap x p u v) (r : Record (size n) x) :
    Sense (strike x n) p u v (decide (0<n)) := by
  cases n with
  | zero => exact ⟨a.gate r,(a.more r).1,fun _ => (a.more r).2⟩
  | succ n =>
    have h := (a.timer r).remaining (Nat.le_refl _)
    rw [Nat.sub_self] at h
    rw [strike,Ruler.add,decide_eq_true (Nat.succ_pos _)]
    exact positive h

end Rule30.Two.Feedback.Five.Arrival
