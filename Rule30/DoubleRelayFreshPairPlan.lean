import Rule30.DoubleRelayFreshPairTrace

/-!
One independent pair of tests at the two singleton writes and
another after every old bit. A crossing reads the old bit before
either test. Neither test changes the companion digit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
set_option Elab.async false

abbrev Tests := Nat → Bits
def on (m : Tests) (r i : Nat) : Bool :=
  if i=1 then (m 0).1 else if i=4 then (m 0).2 else
  if 8≤i ∧ i<4*r+6 then
    if i%4=0 then (m (i/4-1)).2 else if i%4=1 then (m (i/4-1)).1 else false
  else false
def revise (i : Nat) (z : Bits) :=
  if i%4=1 then invert true z else swap (invert true (swap z))
def save (m : Tests) (r : Nat) (z : Bits) : Nat → Bits
  | 0 => z
  | i+1 => let y := save m r z i
           if on m r i then revise i y else y
def combine (z u : Bits) : Bits := (z.1 ^^ u.1,z.2 ^^ u.2)
def heldPair (m : Tests) (r : Nat) (z : Bits) (j : Nat) := save m r z (4*j+6)

theorem positions {m : Tests} {r i : Nat} (h : on m r i=true) :
    i=1 ∨ i=4 ∨ ∃ j<r,i=4*j+6+2 ∨ i=4*j+6+3 := by
  by_cases a : i=1
  · exact .inl a
  by_cases b : i=4
  · exact .inr (.inl b)
  rw [on,if_neg a,if_neg b] at h
  split at h
  · refine .inr (.inr ⟨i/4-2,by omega,?_⟩)
    split at h
    · omega
    split at h
    · omega
    contradiction
  contradiction

theorem crossingOp (d : Word) (j u : Nat) (l : j<d.length)
    (b : 2≤u) (t : u<4) : instruction d (4*j+6+u)=op true := by
  rw [instruction,if_neg (by omega),if_pos (by unfold resume;omega),
    show 4*j+6+u-4=entry j+u by unfold entry;omega,
    Admission.running _ _ _ l t,action,if_neg (by omega)]
  rfl

theorem available (d : Word) (m : Tests) (i : Nat) (h : on m d.length i=true) :
    ∃ e,instruction d i=op e := by
  rcases positions h with rfl|rfl|⟨j,l,rfl|rfl⟩
  · exact ⟨false,rfl⟩
  · exact ⟨false,rfl⟩
  · exact ⟨true,crossingOp _ _ _ l (by decide) (by decide)⟩
  exact ⟨true,crossingOp _ _ _ l (by decide) (by decide)⟩

theorem adjusted (d : Word) (m : Tests) (i : Nat) (h : on m d.length i=true) (y : Bits) :
    invertFirst (code d y (i+1))=code d (revise i y) (i+1) := by
  rcases positions h with rfl|rfl|⟨j,l,rfl|rfl⟩
  · exact inverted y
  · exact inverted (swap y)
  · rw [show 4*j+6+2+1=4*j+6+3 by omega,crossAt _ _ _ _ l (by decide),
      crossAt _ _ _ _ l (by decide),revise,if_neg (by omega)]
    exact inverted (swap y)
  rw [show 4*j+6+3+1=4*j+6+4 by omega,crossAt _ _ _ _ l (by decide),
    crossAt _ _ _ _ l (by decide),revise,if_pos (by omega)]
  exact inverted y

theorem advanced (d : Word) (m : Tests) (z : Bits) (i : Nat) (l : i<turns d) :
    let q := instruction d i (code d (save m d.length z i) i)
    (if on m d.length i then invertFirst q else q)=code d (save m d.length z (i+1)) (i+1) := by
  dsimp only
  rw [progress _ _ _ l,save]
  split
  · exact adjusted _ _ _ (by assumption) _
  rfl

theorem youngPair (m : Tests) (r : Nat) (z : Bits) :
    save m r z 2=(z.1 ^^ (m 0).1,z.2) ∧
      save m r z 5=combine z (m 0) ∧ heldPair m r z 0=combine z (m 0) := by
  have c : ∀ x : Bits, (if x.1 then revise 1 z else z)=(z.1 ^^ x.1,z.2) ∧
      (if x.2 then revise 4 (z.1 ^^ x.1,z.2) else (z.1 ^^ x.1,z.2))=combine z x := by
    intro x;cases x;cases z;decide +revert +kernel
  change save m r z 2=_ ∧ save m r z 5=_ ∧ save m r z 6=_
  have a : save m r z 2=(z.1 ^^ (m 0).1,z.2) := (c (m 0)).1
  have b : save m r z 5=combine z (m 0) := by
    change (if (m 0).2 then revise 4 (save m r z 2) else save m r z 2)=_
    rw [a];exact (c (m 0)).2
  exact ⟨a,b,b⟩

theorem spanPair (m : Tests) (r : Nat) (z : Bits) (j : Nat) (l : j<r) :
    let n := 4*j+6
    let y := heldPair m r z j
    save m r z (n+1)=y ∧ save m r z (n+2)=y ∧
    save m r z (n+3)=(y.1,y.2 ^^ (m (j+1)).2) ∧
    heldPair m r z (j+1)=combine y (m (j+1)) := by
  let n := 4*j+6
  have a : on m r n=false := by
    unfold n
    rw [on,if_neg (by omega),if_neg (by omega)]
    split <;> simp [show (4*j+6)%4=2 by omega]
  have b : on m r (n+1)=false := by
    unfold n
    rw [on,if_neg (by omega),if_neg (by omega)]
    split <;> simp [show (4*j+6+1)%4=3 by omega]
  have c : on m r (n+2)=(m (j+1)).2 := by
    unfold n
    rw [on,if_neg (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega),
      show (4*j+6+2)/4-1=j+1 by omega]
  have d : on m r (n+3)=(m (j+1)).1 := by
    unfold n
    rw [on,if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),
      if_pos (by omega),show (4*j+6+3)/4-1=j+1 by omega]
  have u : save m r z (n+1)=save m r z n := by rw [save];simp [a]
  have v : save m r z (n+2)=save m r z n := by rw [save];simp [b,u]
  let y := save m r z n
  have w : save m r z (n+3)=(y.1,y.2 ^^ (m (j+1)).2) := by
    rw [save]
    rw [c,v,revise,if_neg (show ¬(n+2)%4=1 by unfold n;omega)]
    change (if (m (j+1)).2 then swap (invert true (swap y)) else y)=_
    cases (m (j+1)).2 <;> simp [swap,invert]
  refine ⟨u,v,w,?_⟩
  unfold heldPair
  rw [show 4*(j+1)+6=n+3+1 by unfold n;omega,save]
  rw [d,w,revise,if_pos (show (n+3)%4=1 by unfold n;omega)]
  unfold combine
  cases (m (j+1)).1 <;> simp [invert,y,n]

theorem stable (m : Tests) (r : Nat) (z : Bits) (i : Nat) (l : 4*r+6≤i) :
    save m r z i=heldPair m r z r := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases v : i<4*r+6
    · rw [show i+1=4*r+6 by omega];rfl
    have u : ¬on m r i=true := by
      intro h
      rcases positions h with a|a|⟨j,t,a⟩ <;> omega
    rw [save]
    rw [if_neg u,ih (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
