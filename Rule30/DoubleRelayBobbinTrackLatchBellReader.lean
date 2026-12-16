import Rule30.DoubleRelayBobbinTrackLatchBellReturns

/-! A fourteen-state listener. Two initial states ignore the priming
pulse and learn the clock scale from the next pulse. The other twelve
store one of three scales and a matched prefix of length zero to three. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell.Reader
set_option Elab.async false

inductive State where
  | start
  | sync
  | track (u : Fin 3) (b : Fin 4)
deriving DecidableEq

def index : State → Fin 14
  | .start => 0
  | .sync => 1
  | .track u b => ⟨2+4*u.val+b.val,by omega⟩

theorem unique {x y : State} (a : index x=index y) : x=y := by
  have e := congrArg Fin.val a
  cases x <;> cases y <;> simp [index] at e ⊢ <;> omega

def rate (d : Nat) : Fin 3 := if d=1 then 0 else if d=2 then 1 else 2
def factor (u : Fin 3) : Nat := if u=0 then 1 else if u=1 then 2 else 4
def scale (u : Fin 3) (d : Nat) := factor u*factor u*d%7

def extend (b : Fin 4) (d : Nat) : Fin 4 :=
  if d=4 then 1 else if d=3 ∧ b=1 then 2 else if d=3 ∧ b=2 then 3 else 0

def next (s : State) (d : Nat) : State :=
  if d=7 then s else match s with
    | .start => .sync
    | .sync => .track (rate d) 0
    | .track u b => .track u (extend b (scale u d))

def rings (s : State) (d : Nat) : Bool :=
  match s with
  | .track u b => decide (d≠7 ∧ b=3 ∧ scale u d=4)
  | _ => false

def state (f : Nat → Nat) : Nat → State
  | 0 => .start
  | n+1 => next (state f n) (f n)

def alarm (f : Nat → Nat) (n : Nat) := rings (state f n) (f n)

def progress (f : Nat → Nat) : Nat → Fin 4
  | 0 => 0
  | i+1 => extend (progress f i) (f i)

private theorem one (b : Fin 4) (d : Nat) : extend b d=1 ↔ d=4 := by
  unfold extend
  split <;> simp_all
  split
  · decide
  split <;> decide

private theorem two (b : Fin 4) (d : Nat) : extend b d=2 ↔ d=3 ∧ b=1 := by
  unfold extend
  split
  · simp_all
  split
  · simp_all
  split <;> simp_all

private theorem three (b : Fin 4) (d : Nat) : extend b d=3 ↔ d=3 ∧ b=2 := by
  unfold extend
  split
  · simp_all
  split
  · simp_all
  split <;> simp_all

theorem complete (f : Nat → Nat) (i : Nat) :
    progress f i=3 ∧ f i=4 ↔ ∃k,i=k+3 ∧ pattern f k := by
  match i with
  | 0 => simp [progress]
  | 1 => simp [progress,three]
  | 2 => simp [progress,three,two]
  | k+3 =>
    rw [progress,three,progress,two,progress,one]
    refine ⟨fun ⟨⟨z,y,w⟩,u⟩ => ⟨k,rfl,w,y,z,u⟩,?_⟩
    rintro ⟨a,e,w,y,z,u⟩
    have := Nat.add_right_cancel e
    subst a
    exact ⟨⟨z,y,w⟩,u⟩

theorem normalized (d : Nat → Nat) (e : d 0<7) (a : adjust d 0=1) (i : Nat) :
    scale (rate (d 0)) (d i)=adjust d i := by
  have good : ∀n : Fin 7,n.val*n.val*n.val%7=1 → factor (rate n.val)=n.val := by
    decide +kernel
  rw [scale,good ⟨d 0,e⟩ a,adjust]

theorem silent (s : State) : next s 7=s ∧ rings s 7=false := by
  cases s <;> simp [next,rings]

theorem rest (f : Nat → Nat) (i n : Nat) (a : ∀j,i≤j → j<i+n → f j=7) :
    state f (i+n)=state f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,state,a _ (by omega) (by omega),(silent _).1]
    exact ih fun k l u => a k l (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell.Reader
