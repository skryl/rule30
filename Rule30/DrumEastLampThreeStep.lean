import Rule30.DrumEastLampThreeCheck

/-! The first write occurs a tick into the slot. The other port is
52 ticks in. A change to the first port leaves the second reading
unchanged. The two interventions share the entire western control. -/
namespace Rule30.DrumEast.Lamp.Three
open DrumMirror.Rail (Held)
open Packet Plan.Packed
open Roll (plain safePlain)
open EdgeTrain (put edit)
open Recurrent (frame frame_add)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def firstWrite (x : Row) (w : Bool) : Row :=
  fun i => run (put (run x 1) 516 w) 12 (i-6)

def second (x : Row) (w : Bool) := frame (firstWrite x w) 3
def update (x : Row) (v w : Bool) := frame (put (second x w) 517 v) 86

theorem sameFirst (x : Row) : firstWrite x (run x 1 516)=frame x 1 := by
  funext i
  rw [firstWrite,Roll.sameWrite,← run_add,frame]
  rfl

theorem sameSecond (x : Row) : second x (run x 1 516)=frame x 4 := by
  rw [second,sameFirst,← frame_add]

theorem automatic (x : Row) : update x (frame x 4 517) (run x 1 516)=frame x 90 := by
  rw [update,sameSecond,Roll.sameWrite,← frame_add]

variable {x : Row} {ys : List Nat} {a b c : Bool}

theorem read (h : Has x 0 660 (word a b c)) : x 17=a ∧ x 655=b ∧ x 521=c := by
  obtain ⟨r,s,t⟩ := cells a b c
  exact ⟨(h 17 (by decide)).symm.trans r,(h 655 (by decide)).symm.trans s,
         (h 521 (by decide)).symm.trans t⟩

theorem tap (h : Has x 0 660 (word a b c)) (g : Gate) :
    run x (delay g) (delay g+offset g : Nat)=value g a b c := by
  obtain ⟨_,l,t⟩ := taps g
  have z := h.after (delay g) l
  rw [Int.zero_add] at z
  rw [Int.natCast_add]
  exact ((z (offset g) (by omega)).symm.trans (t a b c))

theorem lamp (h : Held x (plain 3++153202::ys) 660 (word a b c)) :
    run (frame x 3) 8 11=a := by
  have u := h.pass (safePlain 3) (lampCheck a b c)
  obtain ⟨p,_⟩ := u.tape.next (by decide +kernel)
  have z := (p.append u.data).after (m:=23) 8 (by decide)
  exact (z 22 (by decide)).symm.trans (pilotBit a)

theorem first (h : Held x (153202::ys) 660 (word a b c)) (w : Bool) :
    run x 1 516=earlyBit a b c ∧ Held (firstWrite x w) ys 653 (edited a b c w) := by
  obtain ⟨p,t⟩ := h.tape.next (by decide +kernel)
  have z : Has (run x 1) (-18) 677 (early a b c) :=
    (p.append h.data).after (m:=677) 1 (by decide)
  refine ⟨(z 534 (by decide)).symm.trans (earlyCheck a b c),?_,?_⟩
  · intro i l u
    refine Eq.trans ?_ (t i l u)
    rw [← sameFirst,firstWrite,firstWrite,Roll.sameWrite]
    apply light_cone
    intro j _ hi
    rw [put,if_neg (by omega)]
  have e : Has (put (run x 1) 516 w) (-18) 677 (edit (early a b c) 534 w) :=
    DrumMirror.replace z 534 w
  have g := e.after (m:=653) 12 (by decide)
  intro i hi
  rw [edited,g i hi,firstWrite]
  congr 1
  omega

theorem ports (h : Held x (plain 90++ys) 660 (word a b c)) (w : Bool) :
    run x 1 516=earlyBit a b c ∧ second x w 517=lateBit a b ∧
    Held (second x w) (plain 86++ys) 652 (late a b c w) := by
  rw [show plain 90=153202::(plain 3++plain 86) by rfl,
    List.cons_append,List.append_assoc] at h
  obtain ⟨l,e⟩ := first h w
  obtain ⟨p,k⟩ := lateCheck a b c w
  have u := e.pass (safePlain 3) p
  exact ⟨l,(u.data 517 (by decide)).symm.trans k,u⟩

theorem write (h : Held x (plain 90++ys) 660 (word a b c)) (v w : Bool) :
    Held (update x v w) ys 660 (word a (dataB a b v) (dataC a c w)) := by
  have g := (ports h w).2.2
  have e : Held (put (second x w) 517 v) (plain 86++ys) 652
      (edit (late a b c w) 517 v) := by
    constructor
    · intro i lo hi
      rw [put,if_neg (by omega)]
      exact g.tape i lo hi
    exact DrumMirror.replace g.data 517 v
  exact e.pass (safePlain 86) (updated a b c w v)

theorem cycle (h : Held x (plain 90++ys) 660 (word a b c)) :
    run x 1 516=earlyBit a b c ∧ frame x 4 517=lateBit a b ∧
    Held (frame x 90) ys 660 (word a (xor b a) (xor c (!a))) := by
  obtain ⟨l,u,_⟩ := ports h (run x 1 516)
  rw [sameSecond] at u
  have e := write h (frame x 4 517) (run x 1 516)
  rw [automatic,u,l] at e
  refine ⟨l,u,?_⟩
  cases a <;> cases b <;> cases c <;> exact e

end Rule30.DrumEast.Lamp.Three
