import Rule30.DoubleRelayBobbinTrackHeddleTrioReplay
import Rule30.Packet
import Rule30.Locality

/-! Causal tests at the three actual head cells. Every low return permits a legal switch of the first head to the other cycle. The other two tests compare downstream bits, without assuming that arbitrary erroneous tapes remain legal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

open Packet (Has evolve)
open Plan.Packed (join)

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem only (j i : Int) (x : Row) : flip x j i ≠ x i ↔ i=j := by
  by_cases l : i=j <;> simp [flip,l]

theorem change (h : Safe x false) (n : Nat) :
    Safe (flip (run x (11*n)) 2) true := by
  have e : flip (run x (11*n)) 2=set (run x (11*n)) true := by
    funext i
    simp only [flip,set]
    by_cases l : i=2
    · subst i;simp [(h.cycle n).result.1]
    simp [l]
  rw [e];exact h.write n

theorem replace (h : Safe x false) (n k : Nat) :
    let y := flip (run x (11*n)) 2
    decode (run y (tick k))=some (state true k) ∧
    bitAt y k=head true k := by
  exact ⟨read (change h n) k,receive (change h n) k⟩

private theorem tip (x : Row) (t : Nat) :
    run (flip x 0) t (↑t)= !run x t (↑t) := by
  induction t with
  | zero => simp [run,flip]
  | succ n ih =>
    have g (j : Int) (l : ↑n<j) : run (flip x 0) n j=run x n j :=
      light_cone fun i a _ => if_neg (by omega)
    rw [run,run,Rule30.step,Rule30.step,show (↑(n+1:Nat):Int)-1=↑n by omega,
      ih,g _ (by omega),g _ (by omega)]
    simp [localRule]

theorem propagate (h : Safe x b) :
    run (flip (run x 3) 0) 3 3=b ∧ run x 6 3=(!b) := by
  have q := (pins h).2.2.2.2.2.1
  have t : run (flip (run x 3) 0) 3 3= !run (run x 3) 3 3 := tip _ 3
  rw [←run_add,show (3:Nat)+3=6 by decide,q,Bool.not_not] at t
  exact ⟨t,q⟩

private theorem cert : (field false 6).all fun z =>
    let u := z ^^^ 8
    (mask 6).testBit (u%64) && (evolve (join 1 3 1 u) 5 &&& 7 == 7) := by
  decide +kernel

theorem feedback (h : Safe x false) :
    Safe (run (flip (run x 6) 3) 5) true := by
  let y := run x 6
  let v := flip y 3
  let z := word y 0 36
  let u := z ^^^ 8
  have chk := List.all_eq_true.mp cert z (h.evolves 6)
  change ((mask 6).testBit (u%64) && (evolve (join 1 3 1 u) 5 &&& 7 == 7)) = true at chk
  simp only [Bool.and_eq_true,beq_iff_eq] at chk
  have r : On y 6 := h.1.always 6
  have w (i : Int) (l : i<3) : v i=y i := if_neg (by omega)
  have a : word v (-3) 3=1 := by
    have p : word y (-3) 3=1 := r.fixed
    rw [←p];simp [word,w]
  have f : Has v 0 36 u := by
    intro i l
    rw [show u=word y 0 36 ^^^ 2^3 by rfl,Nat.testBit_xor,Nat.testBit_two_pow,
      Center.word_bit _ _ l]
    change _=flip y 3 _
    rw [flip]
    by_cases e : i=3
    · simp [e]
    simp [e,Ne.symm e,show (↑i:Int)≠3 by omega]
  have small : word v 0 6=u%64 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 64=2^6 by decide,Nat.testBit_mod_two_pow]
    by_cases l : i<6
    · rw [Center.word_bit _ _ l,f i (by omega)];simp [l]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [l]
  have rv : On v 6 := ⟨fun i l => (w i (by omega)).trans (r.base i l),a,by rw [small];exact chk.1⟩
  have endOn : On (run v 5) 0 :=
    ((((rv.next (by decide)).next (by decide)).next (by decide)).next (by decide)).next (by decide)
  have prev : Has v (-3) 3 1 := by
    intro i l
    rw [←a,Center.word_bit _ _ l]
  have window : Has (run v 5) 2 3 (evolve (join 1 3 1 u) 5) :=
    (prev.append f).after 5 (by decide)
  have all (k : Nat) (l : k<3) : run v 5 (2+↑k)=true := by
    have d := congrArg (fun n : Nat => n.testBit k) chk.2
    have j : (7:Nat).testBit k=true :=
      (show ∀i : Fin 3,(7:Nat).testBit i.val=true by decide) ⟨k,l⟩
    simp only [Nat.testBit_and,j,Bool.and_true,window k l] at d
    exact d
  exact Hold.high (Heddle.start.mpr endOn) (all 0 (by decide))
    (all 1 (by decide)) (all 2 (by decide))

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
