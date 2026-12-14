import Rule30.CompassRadixInstall

/-!
The address is the current place within the first non-full digit.
The orientation of that place follows the higher block. The formula
is for the proof and is absent from the event detector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

theorem smallerFull {w c : Nat} {p : Program} (a : ¬c%(top w p+1)<top w p) :
    p.tail.length+c/(top w p+1)<p.length+c := by
  apply smaller
  rintro ⟨rfl,rfl⟩
  simp only [Nat.zero_mod,top] at a
  omega

def pointer (w : Nat) (p : Program) (c : Nat) : Nat :=
  let m := top w p
  let d := c%(m+1)
  let r := c/(m+1)
  if d<m then
    if sign w m (rank (w+1) p.tail r) then m-d-1 else d
  else w+1+pointer (w+1) p.tail r
termination_by p.length+c
decreasing_by apply smallerFull;assumption

theorem counter {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    terminal w (rank w p c) (pointer w p c) ∧
      rank w p (c+1)=write (rank w p c) (pointer w p c) := by
  let m := top w p
  let d := c%(m+1)
  let r := c/(m+1)
  let h := rank (w+1) p.tail r
  have f : m≤w := fits a p
  have x : (m+1)*r+d=c := Nat.div_add_mod _ _
  have y : d<m+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have u : rank w p c=block w m d h := opened a p c
  rw [u,pointer]
  by_cases g : d<m
  · rw [if_pos g]
    have t := (nextSlot f g h).2
    have e : c+1=(m+1)*r+(d+1) := by omega
    have s : rank w p (c+1)=block w m (d+1) h := by
      rw [e];exact splitDigit a p (by change d+1≤m;omega) r
    obtain ⟨i,b,k⟩ := advance f g h
    exact ⟨t,s.trans (k.trans (by rw [only b t]))⟩
  rw [if_neg g]
  have z : d=m := by omega
  have e : c+1=(m+1)*(r+1)+0 := by rw [Nat.mul_succ];omega
  have s : rank w p (c+1)=block w m 0 (rank (w+1) p.tail (r+1)) := by
    rw [e];exact splitDigit a p (Nat.zero_le _) (r+1)
  obtain ⟨b,k⟩ := counter (Nat.succ_pos w) p.tail r
  have t := carrySlot f b
  obtain ⟨i,v,j⟩ := overflow f ⟨_,b,k⟩
  rw [z]
  exact ⟨t,s.trans (j.trans (by rw [only v t]))⟩
termination_by p.length+c
decreasing_by exact smallerFull g

theorem step {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    moves w (rank w p c) (rank w p (c+1)) :=
  ⟨_,counter a p c⟩

theorem increasing {w : Nat} (a : 0<w) (p : Program) (c r : Nat) :
    rank w p c+r≤rank w p (c+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have u := strict (step a p (c+r))
    rw [←Nat.add_assoc c];omega

end Rule30.Rotor.Front.Pair.Compass.Radix
