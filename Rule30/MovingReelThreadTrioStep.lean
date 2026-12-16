import Rule30.MovingReelThreadTrioGate

/-!
A complete 39-tick block rotates the three slots. The early
site is the first bit. The later sites report the previous first
bit, now in the third slot.
-/
namespace Rule30.MovingReel.ThreadTrio
open March (joined cropped dedup)
open March.Fifo (trim)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

variable {z : Row} {b : Slot} {d : Mode} {t : Nat}

theorem Inside.next (l : t<39) (h : Inside b d z t) (e : z (-20)=west.testBit t) :
    (west.testBit t=true ∨ z (-19)=east.testBit t) ∧
    Inside b d (step (act (flip d) t z)) (t+1) := by
  obtain ⟨w,s,g,a⟩ := h
  rw [show 39-t=39-(t+1)+1 by omega] at a
  have f := state g a
  rw [verify,Bool.and_eq_true] at a
  refine ⟨f.1,_,_,?_,a.2⟩
  have r : trim (cuts b d) t w≤w := by unfold trim;split <;> omega
  rw [←cropped _ _ _ w r,show (-19:Int)= -20+1 by decide,Center.Masks.word_next,
    shield _ _ _ _ (by decide),e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ r)]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-20:Int)+1= -19 by decide]
  rcases extend (act (flip d) t z) (-19) w with a|a <;>
    simp only [a,update _ f.2.2.2.2,choices,List.mem_cons] <;> simp

theorem Inside.finish (h : Inside b d z 39) : word (view z (-18)) (-1) (stop d)=token (rotate b) (stop d) := by
  obtain ⟨w,s,g,a⟩ := h
  rw [Nat.sub_self,verify,Bool.and_eq_true] at a
  have f := List.all_eq_true.mp a.2 _ g
  rw [beq_iff_eq,cropped _ _ _ _ (of_decide_eq_true a.1)] at f
  rw [Center.words_equal (y:=z) (b:= -19) (fun i _=>by rw [view];congr 1;omega)]
  exact f

theorem Live.along (d : Mode) (h : Live z b (start d)) :
    Live (after z (flip d)) (rotate b) (stop d) ∧ evolve z (flip d) 35 28=b.1 ∧
      (d≠.light → evolve z (flip d) 3 47=(!b.2.2)) ∧
      (d≠.light → evolve z (flip d) 4 46=b.2.2) := by
  have f := pass (flip d) h.wall (Inside b d) (by
    intro g
    refine ⟨18+start d,[head+2^18*token b (start d)],?_,checked b d⟩
    change word z (-19) (18+start d)∈_
    rw [joined,g,show (-19:Int)+↑(18:Nat)= -1 by decide,h.data]
    simp) (fun l a e=>a.next l e)
  refine ⟨⟨f.1,(f.2 39 (by decide)).finish⟩,?_,?_,?_⟩
  · obtain ⟨w,s,g,e⟩ := f.2 35 (by decide)
    exact (state (n:=3) g e).2.1 rfl
  · obtain ⟨w,s,g,e⟩ := f.2 3 (by decide)
    exact (state (n:=35) g e).2.2.1 rfl
  obtain ⟨w,s,g,e⟩ := f.2 4 (by decide)
  exact (state (n:=34) g e).2.2.2.1 rfl

theorem normal (z : Row) (t : Nat) : evolve z false t=run z t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evolve,act,ih,run,Bool.false_eq_true,and_false,↓reduceIte]

theorem before (z : Row) (t : Nat) (e : t≤4) : evolve z true t=run z t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,act,if_neg (by omega),ih (by omega),run]

theorem later (z : Row) (n : Nat) : evolve z true (5+n)=run (toggle (run z 4)) (1+n) := by
    induction n with
    | zero =>
      rw [Nat.add_zero,show 5=4+1 by decide,evolve,act,if_pos (by simp),before z 4 (by decide)]
      rfl
    | succ n ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,evolve,act,if_neg (by omega),ih]
      rfl


end Rule30.MovingReel.ThreadTrio
