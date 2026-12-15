import Rule30.HiddenTileDrum

/-! A single high site moves a front through the field indefinitely.
The eastern half-line is entirely free, including the next cell. -/
namespace Rule30.HiddenTile.Drum

def head (q : Nat) (a : Bool) : Nat :=
  match q with
  | 0 => 9
  | 1 => 14
  | 2 => 3
  | _ => if a then 13 else 5

def front (q : Nat) (a : Bool) (i : Int) :=
  if i< -3 then lane q i else (head q a).testBit (i+3).toNat

def patch (q : Nat) (a e : Bool) (i : Int) :=
  if i≤0 then front q a i else e

def State (x : Row) (j : Int) (q : Nat) := ∃ a, ∀ i≤j, x i=front q a (i-j)

set_option maxHeartbeats 2000000 in
theorem crossing : ∀ q : Fin 7, ∀ a e : Bool, ∃ b : Bool, ∀ u : Fin 5,
    let i := ↑u.val-(4:Int)
    i+move q.val≤0 →
    step (patch q.val a e) i=front ((q.val+1)%7) b (i+move q.val) := by
  decide +kernel

theorem quietFront : ∀ q : Fin 7, ∀ a : Bool, ∀ u : Fin 3,
    ¬Mark (front q.val a) (-1-↑u.val) := by
  unfold Mark
  decide +kernel

variable {x : Row} {j : Int} {q : Nat}

theorem State.advance (h : State x j q) (l : q<7) :
    State (step x) (j-move q) ((q+1)%7) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,g⟩ := crossing ⟨q,l⟩ a (x (j+1))
  have z : 0≤move q := by unfold move;split <;> omega
  refine ⟨b,?_⟩
  intro i hi
  by_cases m : i<j-4
  · rw [step,p _ (by omega),p _ (by omega),p _ (by omega),
      front,if_pos (by omega),front,if_pos (by omega),front,if_pos (by omega),
      front,if_pos (by unfold move;split <;> omega),
      show i-1-j=i-j-1 by omega,show i+1-j=i-j+1 by omega,
      show i-(j-move q)=i-j+move q by omega]
    exact (applyLane l (i-j)).1
  have s : ∀ k≤j+1, x k=patch q a (x (j+1)) (k-j) := by
    intro k lk
    rw [patch]
    split
    · exact p _ (by omega)
    rw [show k=j+1 by omega]
  have y := g ⟨(i-j+4).toNat,by omega⟩
  dsimp only at y
  rw [show ↑(i-j+4).toNat-(4:Int)=i-j by omega] at y
  rw [step,s (i-1) (by omega),s i (by omega),s (i+1) (by omega),
    show i-1-j=i-j-1 by omega,show i+1-j=i-j+1 by omega,
    show i-(j-move q)=i-j+move q by omega]
  exact y (by omega)

theorem State.hold (h : State x j 0) (l : q<7) : State (run x q) j q := by
  induction q with
  | zero => exact h
  | succ q ih =>
    have z := (ih (by omega)).advance (by omega)
    rw [move,if_neg (by omega),Int.sub_zero,Nat.mod_eq_of_lt l] at z
    exact z

theorem State.slide (h : State x j 0) : State (run x 7) (j-1) 0 :=
  (h.hold (q:=6) (by decide)).advance (by decide)

theorem State.quiet (h : State x j q) (l : q<7) (w : 0<j) : ¬alarm.fires x := by
  obtain ⟨a,p⟩ := h
  rw [firing,Mark,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),
    show (0:Int)-4-j= -j-4 by omega,show (0:Int)-3-j= -j-3 by omega,
    show (0:Int)-2-j= -j-2 by omega,show (0:Int)-1-j= -j-1 by omega,Int.zero_sub]
  by_cases u : 4≤j
  · rw [front,if_pos (by omega),front,if_pos (by omega),front,if_pos (by omega),
      front,if_pos (by omega),front,if_pos (by omega)]
    exact (applyLane l (-j)).2
  rw [show -j= -1-↑(j-1).toNat by omega]
  exact quietFront ⟨q,l⟩ a ⟨(j-1).toNat,by omega⟩

theorem State.hit (h : State x 0 0) : alarm.fires x := by
  obtain ⟨a,p⟩ := h
  rw [firing,Mark,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)]
  cases a <;> decide

end Rule30.HiddenTile.Drum
