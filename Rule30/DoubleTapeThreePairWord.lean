import Rule30.DoubleTapeThreePairTest

/-! Every ternary map has a seven-key word containing no adjacent
ones. Both ends avoid 1. The self-inverse pair of 1s is reserved
for instruction boundaries. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

def number (a b c : State) :=
  [2178,570,630,450,1890,270,420,243,1863,1908,432,81,624,2186,621,
    252,455,1911,1878,246,405,273,1913,453,636,626,2184][index a b c]!

def key (m i : Nat) : Key := ⟨(m/3^(6-i))%3,Nat.mod_lt _ (by decide)⟩

def word (f : Map) (i : Nat) := key (number (f 0) (f 1) (f 2)) i

private def applyWord (w : Nat) (q : State) :=
  next (key w 6) (next (key w 5) (next (key w 4) (next (key w 3)
    (next (key w 2) (next (key w 1) (next (key w 0) q))))))

private theorem codes (a b c q : State) :
    applyWord (number a b c) q=(if q=0 then a else if q=1 then b else c) := by
  decide +revert +kernel

theorem clean (f : Map) : word f 0≠1 ∧ word f 6≠1 ∧
    ∀ i<6, ¬(word f i=1 ∧ word f (i+1)=1) := by
  have a (r s t : State) :
      let w := number r s t
      key w 0≠1 ∧ key w 6≠1 ∧ ∀ i : Fin 6, ¬(key w i=1 ∧ key w (i.val+1)=1) := by
    decide +revert +kernel
  obtain ⟨u,v,g⟩ := a (f 0) (f 1) (f 2)
  exact ⟨u,v,fun i hi => g ⟨i,hi⟩⟩

theorem block {s : Script} (f : Map) (i : Nat) (q : State)
    (h : ∀ r<7, s (i+r)=word f r) : state s q (i+7)=f (state s q i) := by
  rw [state,state,state,state,state,state,state,h 6 (by decide),h 5 (by decide),
    h 4 (by decide),h 3 (by decide),h 2 (by decide),h 1 (by decide),
    show s i=word f 0 from h 0 (by decide)]
  refine (codes (f 0) (f 1) (f 2) (state s q i)).trans ?_
  generalize state s q i=r
  rcases (show ∀ z : State, z=0 ∨ z=1 ∨ z=2 by decide) r with rfl|rfl|rfl <;> rfl

def cell (a b c : Map) (r : Nat) : Key :=
  if r<2 then 1 else if r<9 then word a (r-2)
  else if r<16 then word b (r-9) else word c (r-16)

theorem marked (a b c : Map) (i : Nat) (hi : i<22) :
    (cell a b c i=1 ∧ cell a b c (i+1)=1) ↔ i=0 := by
  obtain ⟨a0,a6,ah⟩ := clean a
  obtain ⟨b0,b6,bh⟩ := clean b
  obtain ⟨c0,c6,ch⟩ := clean c
  by_cases u : i=0
  · subst i;exact iff_of_true ⟨rfl,rfl⟩ rfl
  refine iff_of_false ?_ u
  unfold cell
  by_cases r : i=1 ∨ i=8 ∨ i=15
  · rcases r with rfl|rfl|rfl <;> simp [a0,b0,c0]
  by_cases f : i<8
  · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega),
      show i+1-2=i-2+1 by omega]
    exact ah _ (by omega)
  by_cases w : i<15
  · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega),show i+1-9=i-9+1 by omega]
    exact bh _ (by omega)
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),show i+1-16=i-16+1 by omega]
  exact ch _ (by omega)

theorem edge (a b c : Map) : cell a b c 22≠1 := (clean c).2.1

theorem move {s : Script} (a b c : Map) (i : Nat) (q : State)
    (h : ∀ r<23, s (i+r)=cell a b c r) :
    state s q (i+23)=c (b (a (state s q i))) := by
  have u : state s q (i+2)=state s q i := by
    rw [state,state,h 1 (by decide),show s i=1 from h 0 (by decide)]
    exact (show ∀ v : State, next 1 (next 1 v)=v by decide) _
  have f := block (s:=s) a (i+2) q (by
    intro j lt
    rw [Nat.add_assoc,h _ (by omega),cell,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left])
  have g := block (s:=s) b (i+9) q (by
    intro j lt
    rw [Nat.add_assoc,h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_pos (by omega),Nat.add_sub_cancel_left])
  have z := block (s:=s) c (i+16) q (by
    intro j lt
    rw [Nat.add_assoc,h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),Nat.add_sub_cancel_left])
  rw [f,u] at g
  rw [g] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
