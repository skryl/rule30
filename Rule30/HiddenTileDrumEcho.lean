import Rule30.HiddenTileDrumRay

/-! A second westbound signal. At relative phase 63 the five cells
01100 suffice. Cells farther east remain entirely unconstrained. -/
namespace Rule30.HiddenTile.Drum.Echo

def signal (q : Nat) (a : Fin 3) : Nat :=
  match q with
  | 0 => 6
  | 1 => if a.val=0 then 10 else 26
  | 2 => if a.val=0 then 11 else 27
  | 3 => if a.val=0 then 8 else 24
  | 4 => if a.val=0 then 13 else 29
  | 5 => if a.val=0 then 4 else 20
  | _ => if a.val=0 then 22 else if a.val=1 then 14 else 30

def edge (q : Nat) (a : Fin 3) (i : Int) :=
  if i<0 then lane q (i+9) else (signal q a).testBit i.toNat

def patch (q : Nat) (a : Fin 3) (e : Bool) (i : Int) :=
  if i≤4 then edge q a i else e

def State (x : Row) (j : Int) (q : Nat) := ∃ a, ∀ i≤j+4, x i=edge q a (i-j)

def nextIndex (q : Nat) (a : Fin 3) (e : Bool) : Fin 3 :=
  if q=0 then (if e then 1 else 0)
  else if q=5 then (if a.val=0 then (if e then 2 else 1) else 0)
  else if e || a.val != 0 then 0 else 1

set_option maxHeartbeats 3000000 in
theorem crossing : ∀ q : Fin 7, ∀ a : Fin 3, ∀ e : Bool, ∀ u : Fin 6,
    let i := ↑u.val-(1:Int)
    i+move q.val≤4 →
    step (patch q.val a e) i=edge ((q.val+1)%7) (nextIndex q.val a e) (i+move q.val) := by
  decide +kernel

variable {x : Row} {j : Int} {q : Nat}

theorem State.advance (h : State x j q) (l : q<7) :
    State (step x) (j-move q) ((q+1)%7) := by
  obtain ⟨a,p⟩ := h
  let b := nextIndex q a (x (j+5))
  have g := crossing ⟨q,l⟩ a (x (j+5))
  have z : 0≤move q := by unfold move;split <;> omega
  refine ⟨b,?_⟩
  intro i hi
  by_cases m : i<j-1
  · rw [step,p _ (by omega),p _ (by omega),p _ (by omega),
      edge,if_pos (by omega),edge,if_pos (by omega),edge,if_pos (by omega),
      edge,if_pos (by unfold move;split <;> omega),
      show i-1-j+9=i-j+9-1 by omega,show i+1-j+9=i-j+9+1 by omega,
      show i-(j-move q)+9=i-j+9+move q by omega]
    exact (applyLane l (i-j+9)).1
  have s : ∀ k≤j+5, x k=patch q a (x (j+5)) (k-j) := by
    intro k lk
    rw [patch]
    split
    · exact p _ (by omega)
    rw [show k=j+5 by omega]
  have y := g ⟨(i-j+1).toNat,by omega⟩
  dsimp only at y
  rw [show ↑(i-j+1).toNat-(1:Int)=i-j by omega] at y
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

theorem State.hit (h : State x (-1) 1) : alarm.fires x := by
  obtain ⟨a,p⟩ := h
  rw [firing,Mark,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)]
  exact (show ∀ b : Fin 3, Mark (edge 1 b) 1 by unfold Mark;decide) a

theorem silent : ∀ q : Fin 7, ∀ a : Fin 3, ¬Mark (edge q.val a) 0 := by
  unfold Mark
  decide +kernel

theorem State.quiet (h : State x j q) (l : q<7) (v : 0≤j) : ¬alarm.fires x := by
  obtain ⟨a,p⟩ := h
  rw [firing,Mark,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)]
  by_cases z : j=0
  · subst j; exact silent ⟨q,l⟩ a
  rw [edge,if_pos (by omega),edge,if_pos (by omega),edge,if_pos (by omega),
    edge,if_pos (by omega),edge,if_pos (by omega),
    show (0:Int)-4-j+9=9-j-4 by omega,show (0:Int)-3-j+9=9-j-3 by omega,
    show (0:Int)-2-j+9=9-j-2 by omega,show (0:Int)-1-j+9=9-j-1 by omega,
    show (0:Int)-j+9=9-j by omega]
  exact (applyLane l (9-j)).2

theorem State.report {k : Nat} (h : State x (↑k-1) 0) :
    First x (7*k+1) := by
  induction k generalizing x with
  | zero =>
    refine ⟨(h.hold (q:=1) (by decide)).hit,?_⟩
    intro i hi
    rw [show i=0 by omega,run]
    obtain ⟨a,p⟩ := h
    rw [firing,Mark,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)]
    exact (show ∀ b : Fin 3, ¬Mark (edge 0 b) 1 by unfold Mark;decide) a
  | succ k ih =>
    have s := h.slide
    rw [show (↑(k+1):Int)-1-1=↑k-1 by omega] at s
    rw [show 7*(k+1)+1=7+(7*k+1) by omega]
    exact (ih s).after fun i hi => (h.hold hi).quiet hi (by omega)

theorem launch {j t : Nat} (h : Before x (field t) j)
    (p : (t+7*j)%91=63)
    (b : ∀ i : Nat, i<5 → x (↑j+↑i)=(6:Nat).testBit i) :
    State x j 0 := by
  refine ⟨0,?_⟩
  intro i hi
  rw [edge]
  split
  · rw [h i (by omega),congruent (u:=63) (j:=i-j) (by omega)]
    rfl
  rw [show signal 0 0=6 by decide,←b _ (by omega),show (↑j:Int)+↑(i-↑j).toNat=i by omega]

end Rule30.HiddenTile.Drum.Echo
