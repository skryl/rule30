import Rule30.BobbinRelayRailCountRise

/-!
Rigidity of the unary profile. In any six consecutive trits of the
seven-symbol cycle, the trit three scans later and two rays earlier
is forced. The four rays before the observed cut may be arbitrary.
The arrivals from the east are unconstrained at all six depths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 2000000

def phase (i : Nat) : Carry :=
  match i%7 with
  | 0 | 4 | 6 => cold
  | 2 => warm
  | _ => hot

structure Four where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def four (x : Tape) (n : Nat) : Four := ⟨x n,x (n+1),x (n+2),x (n+3)⟩
def middle (v : Four) (q : Carry) := (q.next v.a).next v.b
def last (v : Four) (q : Carry) := ((middle v q).next v.c).next v.d
def advance (v : Four) (q : Carry) : Four :=
  ⟨(q.next v.a).bit,(middle v q).bit,((middle v q).next v.c).bit,(last v q).bit⟩

theorem mid (x : Tape) (n : Nat) : middle (four x n) (state x n)=state x (n+2) := rfl
theorem endAt (x : Tape) (n : Nat) : last (four x n) (state x n)=state x (n+4) := rfl
theorem moves (x : Tape) (n : Nat) : advance (four x n) (state x n)=four (scan x) n := rfl

def alphabet := [cold,warm,hot]
theorem letter (q : Carry) : q∈alphabet := by cases q <;> decide

/-- Can the next k arrivals produce the prescribed suffix? -/
def possible (i : Nat) (v : Four) : Nat → Bool
  | 0 => true
  | k+1 => alphabet.any fun q =>
    decide (last v q=phase i) && possible (i+1) (advance v q) k

/-- Skip k matched trits, then check the middle trit on all paths
that can match three more outputs. -/
def forced (m : Carry) (i : Nat) (v : Four) : Nat → Bool
  | 0 => alphabet.all fun q =>
    if last v q=phase i then
      decide (middle v q=m) || !possible (i+1) (advance v q) 2
    else true
  | k+1 => alphabet.all fun q =>
    if last v q=phase i then forced m (i+1) (advance v q) k else true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem table : ∀ i : Fin 7, ∀a b c d : Bool,
    forced (phase i.val) i.val ⟨a,b,c,d⟩ 3=true := by
  decide +kernel

theorem cycle (i j : Nat) (e : i%7=j%7) : phase i=phase j := by rw [phase,phase,e]

theorem phases (i j : Nat) {n : Nat} (e : i%7=j%7) (v : Four) :
    possible i v n=possible j v n := by
  induction n generalizing i j v with
  | zero => rfl
  | succ n ih =>
    rw [possible,possible,cycle i j e]
    exact congrArg (List.any alphabet) (by funext q;rw [ih (i+1) (j+1) (by omega)])

theorem periods (m : Carry) (i j : Nat) {n : Nat} (e : i%7=j%7) (v : Four) :
    forced m i v n=forced m j v n := by
  induction n generalizing i j v with
  | zero =>
    rw [forced,forced,cycle i j e]
    exact congrArg (List.all alphabet) (by funext q;rw [phases (i+1) (j+1) (by omega)])
  | succ n ih =>
    rw [forced,forced,cycle i j e]
    exact congrArg (List.all alphabet) (by funext q;rw [ih (i+1) (j+1) (by omega)])

theorem checked (i : Nat) (v : Four) : forced (phase i) i v 3=true := by
  rw [periods _ i (i%7) (by omega),cycle i (i%7) (by omega)]
  exact table ⟨i%7,by omega⟩ v.a v.b v.c v.d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
