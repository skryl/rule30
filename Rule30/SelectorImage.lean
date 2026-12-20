import Rule30.SelectorQuery

/-!
How the input row can be prepared directly. Each stored 14-, 20-
or 34-site block has a fixed image after the eight-tick prefix of a
clock pulse. These images concatenate without any interaction across
block boundaries. Both 34-site images coincide away from bit 17.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def image (s : Tape) := fillTrace Write.eight s

theorem picture (a : Distance x n 1) (h : drop x n=s) :
    drop (steps x 8) n=image s := by
  have t := a.future
  have u : trace (steps x 8) n 8=Write.eight :=
    (Live.split (u:=Write.eight) (a:=digits "1220") t).1
  rw [Repeat.before,u,h,image]

theorem first (s : Tape) : Distance (pad s) 168 1 :=
  (show Distance (pad s) 168 (1+7) from (init s).1.pulses).split.1

theorem display (s : Tape) : drop (steps (pad s) 8) 168=image s :=
  picture (first s) (init s).2

theorem pieces {m w : Nat} (f : Steady history history w m) (s : Tape) :
    image (Rec.concat w.testBit m s) =
      Rec.concat (Repeat.manyBits Write.eight w).testBit m (image s) := by
  let u := Rec.concat w.testBit m s
  have h : drop (pad u) 168=u := (init u).2
  have g : drop (steps (pad u) 12) 168=
      Rec.concat w.testBit m (fillTrace history s) := by
    have b := first u
    rw [Repeat.before,show trace _ _ _=history from b,h]
    apply Eq.symm
    have e := Repeat.packed history (Rec.concat w.testBit m (fillTrace history s))
    rw [Race.Guard.Stable.unpack f.1,Repeat.unpacked] at e
    have a : ∀i<m,w.testBit i=fillTrace history w.testBit i :=
      fun i l => (f.2 ⟨i,l⟩).symm
    have eq : u=Rec.concat (Repeat.unscan history w.testBit) m s := by
      funext i
      unfold u
      rw [Rec.concat,Rec.concat]
      split
      · have t := Zero.Cycle.undo a history i (by assumption)
        rw [Repeat.unpacked] at t
        exact t.symm
      rfl
    rw [eq]
    exact e.symm
  obtain ⟨z,_⟩ := Stage.unpack g
  have r := f.periods z 1 (by rw [At,train_size];exact first u)
  rw [At,train_size] at r
  have q := picture (n:=168+m) (x:=pad u) (s:=s) r
    (by rw [Rec.split,h];exact Rec.tail _ _ _)
  rw [Rec.split,display] at q
  funext j
  rw [Rec.concat]
  split
  next l =>
    have a : ∀i<m,u i=w.testBit i := fun _ lt => if_pos lt
    have t := fillLocalMany a Write.eight j l
    rw [Repeat.many_ok] at t
    exact t
  next l =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m≤j)
    rw [Nat.add_sub_cancel_left]
    exact congrFun q i

end Rule30.Selector
