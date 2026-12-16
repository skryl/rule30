import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapQueue

/-!
On the shifted orbit every six-bit letter replaces one.
Every variable letter appends itself exactly 2c groups before
its successor arrives. On the finite orbit the first 2(m+1)
groups replace one each, and then only even groups do.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def remaining (c m : Nat) (b : Bool) (i : Nat) :=
  if b then 2*c else 2*c-(i-2*(m+1))/2

def nextLetter (c m : Nat) (b : Bool) (v : Stream) (i : Nat) :=
  if i%2=0 then U (b && symbol c m b v i) else A

variable {n m c i j : Nat} {b : Bool} {v : Stream}

theorem width (a : room n (m+1) c) (h : b=true ∨ i<limit c (m+1)) :
    0<remaining c m b i := by
  unfold room at a;unfold limit at h
  cases b <;> simp [remaining] at h ⊢ <;> omega

theorem replace (c m : Nat) (b : Bool) (v : Stream) (i : Nat) (w : Tape) :
    after (cfg (2*c+i) (pack b (letter c m b v i++w))) 6 =
      cfg (2*c+i+1) (pack b
        (if b=true ∨ i%2=0 ∨ i/2≤m then w++nextLetter c m b v i else w)) := by
  rw [letter,nextLetter]
  by_cases e : i%2=0
  · rw [if_pos e,if_pos e,if_pos (.inr (.inl e))]
    exact second (by omega) _ _ _
  rw [if_neg e,if_neg e]
  by_cases h : i/2≤m
  · rw [if_pos h,if_pos (.inr (.inr h))]
    exact padding (by omega) _ _
  simp only [if_neg h,e,h,or_false]
  exact last (by omega) _ _

theorem tail_letter (a : room n (m+1) c) (v : Stream) (b : Bool) (i : Nat) :
    letter c m b v (i+remaining c m b i)=nextLetter c m b v i := by
  unfold room at a
  cases b with
  | false =>
    have p : m<(i+remaining c m false i)/2 := by unfold remaining;rw [if_neg (by decide)];omega
    rw [letter,if_neg (by omega : ¬(i+remaining c m false i)/2≤m),nextLetter]
    simp [symbol,p,Nat.not_le_of_lt p,A]
  | true =>
    rw [remaining,if_pos rfl,letter,nextLetter,show (i+2*c)%2=i%2 by omega,
      if_neg (by omega : ¬(i+2*c)/2≤m),symbol,symbol]
    simp [show (i+2*c)/2=i/2+c by omega]

theorem intake_next (a : room n (m+1) c) (v : Stream) (h : b=true ∨ i<limit c (m+1)) :
    let w := series c m b v i (remaining c m b i)
    let u := series c m b v (i+1) (remaining c m b (i+1))
    after (cfg (2*c+i) (pack b w)) 6=cfg (2*c+(i+1)) (pack b u) := by
  have f := width a h
  dsimp only
  rw [show remaining c m b i=remaining c m b i-1+1 by omega,series,←Nat.add_assoc,replace]
  split
  · rename_i p
    have e : remaining c m b (i+1)=remaining c m b i-1+1 := by
      cases b <;> simp [remaining] at p f ⊢ <;> omega
    rw [e,back,show i+1+(remaining c m b i-1)=i+remaining c m b i by omega,
      tail_letter a]
  rename_i p
  have e : remaining c m b (i+1)=remaining c m b i-1 := by
    cases b <;> simp [remaining] at p f ⊢ <;> omega
  rw [e]

theorem intake (a : room n (m+1) c) (v : Stream) (h : b=true ∨ i≤limit c (m+1)) :
    state c m b v (2*c+i)=
      cfg (2*c+i) (pack b (series c m b v i (remaining c m b i))) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,generated,show remaining c m b 0=2*c by simp [remaining]]
  | succ i ih =>
    rw [←Nat.add_assoc,advance,ih (h.imp_right (by omega)),Nat.add_assoc]
    exact intake_next a v (h.imp_right (by omega))

theorem post (a : room n (m+1) c) (v : Stream) (h : b=true ∨ i<limit c (m+1)) :
    ∃w,state c m b v (2*c+i)=cfg (2*c+i) (pack b (letter c m b v i++w)) := by
  have f := width a h
  rw [intake a v (h.imp_right (by omega)),show remaining c m b i=remaining c m b i-1+1 by omega,
    series]
  exact ⟨_,rfl⟩

theorem empty (a : room n (m+1) c) (v : Stream) :
    state c m false v (finalGroup (m+1) c)=cfg (finalGroup (m+1) c) [] := by
  rw [show finalGroup (m+1) c=2*c+limit c (m+1) by unfold finalGroup limit;omega,
    intake a v (.inr (Nat.le_refl _)),
    show remaining c m false (limit c (m+1))=0 by simp [remaining,limit];omega,series]
  rfl

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
