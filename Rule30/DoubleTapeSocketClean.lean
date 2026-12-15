import Rule30.DoubleTapeSocketUnit

/-! The single endpoint decision leaves the whole lower half-line
alone through the signed unit transfer. At the final tick the
only changes at or below ray 185 are the two adjacent pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer prepared gateWord)
open Center (word_bit)
open Center.Reverse (short)
set_option Elab.async false

private def input (w : Nat) (h : Bool) (s : Nat) :=
  (w ||| (gateWord false true false h <<< 6)) ||| (s <<< 26)

set_option maxHeartbeats 6000000 in
private theorem table (w : Fin 64) (h : Bool) (s : Fin 4) :
    let z := input w.val h s.val
    let q := input w.val false 0
    evolve z 11 &&& 15=evolve q 11 &&& 15 ∧
    evolve z 12 &&& 15=evolve q 12 &&& 15 := by
  decide +revert +kernel

variable {x y : Row} {n m : Nat} {h g : Bool}

private theorem stable (f : Fits x 184 20 (gateWord false true false h))
    (t : Nat) (ht : t=11 ∨ t=12) (i : Nat) (hi : i<4) :
    frame x t (178+i)=
      (evolve (input (Center.Reverse.word x 178 6) false 0) t &&& 15).testBit i := by
  let w := Center.Reverse.word x 178 6
  let s := Center.Reverse.word x 204 2
  have hw : w<64 := short ..
  have hs : s<4 := short ..
  have low : Fits x 178 6 w := fun _ hi => (word_bit _ _ hi).symm
  have mid : Fits x 178 26 (w ||| (gateWord false true false h <<< 6)) := low.join f hw
  have top : Fits x 204 2 s := fun _ hi => (word_bit _ _ hi).symm
  let z := input w h s
  have all : Fits x 178 28 z := by
    apply mid.join top
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hw (by decide)) (by cases h <;> decide)
  let y : Row := fun j => z.testBit (j-178).toNat
  have p : Packed y 178 z := by
    intro j
    unfold y
    rw [show ((178:Int)+j-178).toNat=j by omega]
  have cert : evolve z t &&& 15=evolve (input w false 0) t &&& 15 := by
    obtain ⟨a,b⟩ := table ⟨w,hw⟩ h ⟨s,hs⟩
    rcases ht with rfl|rfl
    · exact a
    exact b
  rw [←cert,Nat.testBit_and,show 15=Rule30.Plan.Packed.ones 4 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,←p.after]
  apply light_cone
  intro j lo top
  have e := (all (j-178).toNat (by omega)).trans (p (j-178).toNat).symm
  rwa [show (178:Int)+↑(j-178).toNat=j by omega] at e

theorem clean (a : Fits x 184 20 (gateWord false true false h))
    (b : Fits y 184 20 (gateWord false true false g))
    (low : ∀ i<184, x i=y i) (t : Nat) (ht : t≤12) (j : Int) (hj : j<182) :
    frame x t j=frame y t j := by
  by_cases small : j+2*t<202
  · apply light_cone
    intro i lo hi
    by_cases tiny : i<184
    · exact low i tiny
    have table (h g : Bool) (d : Fin 18) :
        (gateWord false true false h).testBit d.val=
          (gateWord false true false g).testBit d.val := by decide +revert +kernel
    rw [show i=184+↑(i-184).toNat by omega,a _ (by omega),b _ (by omega)]
    exact table _ _ ⟨(i-184).toNat,by omega⟩
  have same : Center.Reverse.word x 178 6=Center.Reverse.word y 178 6 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<6
    · rw [word_bit _ _ lt,word_bit _ _ lt,low _ (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [show j=178+↑(j-178).toNat by omega,stable a _ (by omega) _ (by omega),
    stable b _ (by omega) _ (by omega),same]

theorem common (a : Timer x n false true false) (b : Timer y m false true false)
    (le : m≤n) (eq : ∀ i<201, x i=y i) (t : Nat) (ht : t<129280*m+5910)
    (j : Int) (hj : j<201) : frame x t j=frame y t j := by
  let z : Row := fun i => if i<201 then x i else prepared false true false i
  have high (i : Int) (hi : 184≤i) : z i=prepared false true false i := by
    unfold z
    split
    · exact a.2 _ hi (by omega)
    rfl
  have same (i : Int) (hi : -1≤i) :
      shift z 201 i=shift (prepared false true false) 201 i :=
    high _ (by omega)
  have edge := prepared.edge false true false
  have q : Rightmost (shift z 201) (stock 820) (-1) :=
    ⟨by rw [same _ (by decide)];exact edge.1,
      fun i hi => (same i (by omega)).trans (edge.2 _ hi)⟩
  exact (a.1.sameLower q (fun _ hi => (if_pos hi).symm) t
    (by unfold Direction.count;omega) _ hj).trans
      (b.1.sameLower q (fun i hi => (eq _ hi).symm.trans (if_pos hi).symm)
        t (by unfold Direction.count;omega) _ hj).symm

theorem unaltered (a : Timer x n false true false) (b : Timer y m false true false)
    (le : m≤n) (eq : ∀ i<201, x i=y i) (t : Nat) (ht : t≤129280*m+5922)
    (j : Int) (hj : j<182) : frame x t j=frame y t j := by
  by_cases early : t<129280*m+5910
  · exact common a b le eq t early _ (by omega)
  have step := common a b le eq (129280*m+5909) (by omega)
  have low (i : Int) (hi : i<184) :
      frame (frame x (129280*m)) 5910 i=frame (frame y (129280*m)) 5910 i := by
    rw [←Ruler.add,←Ruler.add,show 129280*m+5910=129280*m+5909+1 by omega,
      Ruler.add x _ 1,Ruler.add y _ 1,tick,tick,step _ (by omega),step _ (by omega),step _ (by omega)]
  have z := clean (entrance (a.remaining le)) (entrance (b.remaining (Nat.le_refl m)))
    low (t-(129280*m+5910)) (by omega) j hj
  rwa [←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add,
    show 129280*m+(5910+(t-(129280*m+5910)))=t by omega] at z

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
