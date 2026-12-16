import Rule30.DrumPocketGate

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! One block with arbitrary future commands. Only the send instruction
admits a diagnostic flip. In the other modes the two pins remain low. -/
open March (joined cropped dedup)
open March.Fifo (trim)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)
variable {z p : Row} {b : Slot} {c : Op} {t : Nat}

theorem Inside.step (l : t<39) (h : Inside c b z t) (e : z (-20)=(west c).testBit t) :
    ((west c).testBit t=true ∨ z (-19)=(east c).testBit t) ∧
    Inside c b (Rule30.step (act false t z)) (t+1) := by
  obtain ⟨w,s,g,a⟩ := h
  rw [show 39-t=39-(t+1)+1 by omega] at a
  have f := state g a
  rw [verify,Bool.and_eq_true] at a
  refine ⟨f.1,_,_,?_,a.2⟩
  have r : trim (cuts c b) t w≤w := by unfold trim;split <;> omega
  rw [act,if_neg (by simp),←cropped _ _ _ w r,show (-19:Int)= -20+1 by decide,
    Center.Masks.word_next,e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ r)]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-20:Int)+1= -19 by decide]
  rcases extend z (-19) w with a|a <;> simp only [a,options,List.mem_cons] <;> simp

def Data (z : Row) (b : Slot) := word z (-1) (size b)=token b

theorem Inside.finish (h : Inside c b z 39) : Data (view z (-18)) (next c b false) := by
  obtain ⟨w,s,g,a⟩ := h
  rw [Nat.sub_self,verify,Bool.and_eq_true] at a
  have f := List.all_eq_true.mp a.2 _ g
  rw [beq_iff_eq,cropped _ _ _ _ (of_decide_eq_true a.1)] at f
  rw [Data,Center.words_equal (y:=z) (b:= -19) (fun i _=>by rw [view];congr 1;omega)]
  exact f

def output (c : Op) (x : Bool) := decide (c=.send) && x
def flip (c : Op) (d : Bool) := decide (c=.send) && d

theorem advance (w : West z (field c p)) (u : Data z b) (d : Bool) :
    let a := flip c d
    let v := output c (front b)
    West (after z a) p ∧ Data (after z a) (next c b d) ∧
      run z 17 (-8)=v ∧ run z 24 (-7)=(!v) ∧ run z 25 (-8)=v := by
  have r : word z (-1) (size b)=token b := u
  by_cases e : c=.send
  · subst c
    have f := pass d w (ThreadPair.Inside b d) (by
      intro g
      refine ⟨18+size b,[ThreadPair.head+2^18*token b],?_,ThreadPair.checked b d⟩
      rw [joined,g,show (-19:Int)+↑(18:Nat)= -1 by decide,r]
      exact List.mem_singleton.mpr rfl) (fun l a v=>a.next l v)
    have before (t : Nat) (l : t≤25) : evolve z d t=run z t := by
      cases d
      · exact normal z t
      exact ThreadPair.before z t l
    refine ⟨f.1,(f.2 39 (by decide)).finish,?_,?_,?_⟩
    · obtain ⟨_,_,g,h⟩ := f.2 17 (by decide)
      rw [←before 17 (by decide)]
      exact (ThreadPair.state (n:=21) g h).2.1 rfl
    · obtain ⟨_,_,g,h⟩ := f.2 24 (by decide)
      rw [←before 24 (by decide)]
      exact (ThreadPair.state (n:=14) g h).2.2.1 rfl
    obtain ⟨_,_,g,h⟩ := f.2 25 (by decide)
    rw [←before 25 (by decide)]
    exact (ThreadPair.state (n:=13) g h).2.2.2.1 rfl
  have f := pass false w (Inside c b) (by
    intro g
    refine ⟨18+size b,[head c%262144+2^18*token b],?_,checked c b e⟩
    rw [joined,g,show (-19:Int)+↑(18:Nat)= -1 by decide,r]
    simp) (fun l a v=>a.step l v)
  have g : next c b d=next c b false := by cases c <;> first | contradiction | rfl
  dsimp only
  rw [g,show flip c d=false by simp [flip,e],show output c (front b)=false by simp [output,e]]
  refine ⟨f.1,(f.2 39 (by decide)).finish,?_,?_,?_⟩
  · obtain ⟨_,_,g,h⟩ := f.2 17 (by decide)
    rw [←normal z 17]
    exact (state (n:=21) g h).2.1 rfl
  · obtain ⟨_,_,g,h⟩ := f.2 24 (by decide)
    rw [←normal z 24]
    exact (state (n:=14) g h).2.2.1 rfl
  obtain ⟨_,_,g,h⟩ := f.2 25 (by decide)
  rw [←normal z 25]
  exact (state (n:=13) g h).2.2.2 rfl

end Rule30.MovingReel.Pocket
