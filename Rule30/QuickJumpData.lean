import Rule30.QuickJumpGate

/-!
The operands occupy two raw cells in a block that starts at site
915+15n. Editing either operand changes nothing else. The left rail
is fixed by the distance and one of two choices of polarity. Its
eventually periodic tail is independent of every parameter.
-/
namespace Rule30.Quick.Seven.Jump

def first (n : Nat) := 934+15*n
def second (n : Nat) := 936+15*n
def margin (n : Nat) := 66495+1085*n

private theorem sites : ∀ f : Form, ∀ a b : Bool,
    (base 0 19 ^^ (mask f a b).testBit 19)=a ∧
    (base 0 21 ^^ (mask f a b).testBit 21)=b := by decide +kernel

private theorem other (f : Form) (a b : Bool) (i : Nat) (l : i≠19) (k : i≠21) :
    (mask f a b).testBit i=(mask f false false).testBit i := by
  have h : ∀ z : Bool, ∀ j, i≠j → (z.toNat <<< j).testBit i=false := by
    intro z j hj
    cases z
    · simp
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,hj,Ne.symm hj]
  simp only [mask,Nat.testBit_xor,h _ _ l,h _ _ k]

private theorem separate (n : Nat) (f : Form) (a b : Bool) (i : Int) :
    source n f a b i =
      if i=first n then a else if i=second n then b else source n f false false i := by
  have j : (offset 60 n:Int)%15=0 := by unfold offset;omega
  unfold source launch
  split
  · next h =>
      rw [h,show (↑(first n):Int)=↑(offset 60 n)+19 by unfold first offset;omega,
        shift _ _ _ j,signal,show (↑(offset 60 n):Int)+19-↑(offset 60 n)=19 by omega,
        if_neg (by decide)]
      exact (sites f a b).1
  split
  · next h =>
      rw [h,show (↑(second n):Int)=↑(offset 60 n)+21 by unfold second offset;omega,
        shift _ _ _ j,signal,show (↑(offset 60 n):Int)+21-↑(offset 60 n)=21 by omega,
        if_neg (by decide)]
      exact (sites f a b).2
  unfold signal
  rw [other f a b _ (by unfold first offset at *;omega) (by unfold second offset at *;omega)]

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem raw (i : Int) :
    initial n g a b u i = if i=first n then a else if i=second n then b
      else initial n g false false u i := by
  by_cases f : i≤0
  · unfold initial Decade.packed
    rw [if_pos f,if_pos f,if_neg (by unfold first;omega),if_neg (by unfold second;omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [initial,initial,Decade.east,Decade.east,word_bit,word_bit]
  by_cases l : j<time n+25
  · rw [if_pos l,if_pos l,separate n _ a b]
  rw [if_neg l,if_neg l,if_neg (by unfold first;unfold time at l;omega),
    if_neg (by unfold second;unfold time at l;omega)]

theorem after (j : Nat) : initial n g a b u (↑(time n)+26+↑j)=u.testBit j := by
  rw [initial,show (↑(time n):Int)+26+↑j=1+↑(time n+25+j) by omega,Decade.east,
    word_bit,if_neg (by omega),show time n+25+j-(time n+25)=j by omega]

private theorem pole (s : Bool) (i : Nat) : panel n s (i+margin n)=Decade.ground 0 i := by
  have p : ∀ j, cap (j+558)=Decade.ground 0 j :=
    Decade.fixed (a:=0) (r:=Decade.ground 0) (fun _ => rfl) introClock 0 36 (by decide)
  have q : ∀ j, socket s (j+744)=Decade.ground 0 j := fun j => by
    rw [show j+744=j+Decade.span 12+558 by unfold Decade.span;omega]
    exact Decade.fixed p _ 0 12 (by decide) j
  rw [show i+margin n=i+Decade.span (time n)+744 by unfold margin Decade.span time;omega]
  exact Decade.fixed q _ _ _ (by unfold time;omega) _

theorem tail (j : Nat) :
    initial n g a b u (-↑(j+margin n))=Decade.ground 0 j := by
  rw [initial,Decade.west,pole]

theorem ground_mod (j : Nat) : Decade.ground 0 (j%155)=Decade.ground 0 j := by
  have a (k : Nat) : Decade.ground 0 (k+155)=Decade.ground 0 k := by
    rw [Decade.ground,Decade.field,Decade.periodic];rfl
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases q : j<155
    · rw [Nat.mod_eq_of_lt q]
    rw [show j=j-155+155 by omega,a,show (j-155+155)%155=(j-155)%155 by omega,ih _ (by omega)]

end Rule30.Quick.Seven.Jump
