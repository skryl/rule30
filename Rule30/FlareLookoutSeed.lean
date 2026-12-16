import Rule30.FlareLookoutSweep

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

theorem addWords (x : Row) (a : Int) (m n : Nat) :
    word x a (m+n)=word x a m+2^m*word x (a+↑m) n := by
  induction m generalizing a with
  | zero => simp [word]
  | succ m ih =>
    rw [Nat.succ_add,word,word,ih,show a+1+↑m=a+↑(m+1:Nat) by omega,
      Nat.pow_succ',Nat.mul_assoc];omega

theorem western {x : Row} (h : Ready x) : word x 96 7=33 := by
  have e : Base x 103 141 := h.1
  unfold Base at e
  simp (disch := decide) only [word,e]
  decide

theorem installed {x : Row} (h : Ready x) :
    ∃ i : Fin 128, word x 96 22=start 6 i.val ∨
      word x 96 22=start 10 i.val ∨ word x 96 22=start 14 i.val := by
  refine ⟨⟨word x 111 7,short x 111 7⟩,?_⟩
  have v : word x 96 22=33+128*(word x 103 8+256*word x 111 7) := by
    rw [show 22=7+15 by decide,addWords,western h]
    change 33+128*word x 103 15=_
    rw [show 15=8+7 by decide,addWords]
    rfl
  have z := (ready.mp h).2
  dsimp only [start]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
