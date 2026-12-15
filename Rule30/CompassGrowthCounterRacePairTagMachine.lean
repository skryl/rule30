import Rule30.CompassGrowthCounterRacePairTagRelay

/-!
The ordinary cyclic tag table (1, ε, 11). Each command occupies
one, one, or nine ticks according to its phase. The first command
starts after a common nine-tick warmup. The alarm is continuously
active and does not use this timing information.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Stop (detector)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules p := if p.val=0 then [true] else if p.val=1 then [] else [true,true]

abbrev State := CTS.Config program
abbrev Tape := List Bool
def state (p : Fin 3) (w : Tape) : State := ⟨p,w⟩
def pair (b : Bool) : Tape := if b then [true,true] else [true]
def tail : Kind → Tape
  | none => [false]
  | some b => pair b

def pad : Nat → Tape → Tape
  | 0,w => w
  | n+1,w => false::true::false::pad n w

def input (n : Nat) (k : Kind) := pad (loops n) (tail k)
def left (n : Nat) (k : Kind) (i : Nat) := pad (loops n-i-1) (tail k)

def read (c : State) (z : Row) := if c.phase.val=1 then middle z else z 8
def duration (c : State) : Nat := if c.phase.val=2 then 9 else 1

def Quiet (z : Row) (t : Nat) := ∀j<t,¬detector.fires (run z j)

/-- Each nonempty case corresponds to one physical command entrance.
The last two active cases also cover the separate one-site intervention. -/
inductive At : State → Row → Prop
  | pre0 (n k i) (h : i<loops n) :
    At (state 0 (false::true::false::left n k i)) (run (seed n k) (stamp i))
  | pre1 (n k i) (h : i<loops n) :
    At (state 1 (true::false::left n k i)) (run (seed n k) (stamp i+1))
  | pre2 (n k i) (h : i<loops n) :
    At (state 2 (false::left n k i)) (run (seed n k) (stamp i+2))
  | stop0 (n) : At (state 0 [false]) (run (seed n none) (start n 0))
  | send (n b j) (l : b=false → j=0) :
    At (state 0 (pair b)) (run (seed n (some b)) (start n j))
  | wait (n b j) (l : b=false → j=0) :
    At (state 1 (pair b)) (run (seed n (some b)) (tap n j))
  | live (n j) : At (state 2 [true]) (run (seed n (some true)) (tap n j+1))
  | erase {z : Row} (h : middle z=true) (e : step z 8=false) (a : Queue.Flare.first z 16) :
    At (state 1 [true,false]) z
  | stop2 {z : Row} (h : z 8=false) (a : Queue.Flare.first z 15) :
    At (state 2 [false]) z
  | empty {p z} (e : detector.eventually z) : At (state p []) z

variable {z : Row} {n i j t s : Nat} {b : Bool} {k : Kind}

theorem queue (n j : Nat) (h : b=false → j=0) :
    Loaded (run (seed n (some b)) (start n j)) b := by
  cases b
  · rw [h rfl];exact first ..
  exact loaded ..

theorem waiting (n j : Nat) (h : b=false → j=0) :
    Waiting (run (seed n (some b)) (tap n j)) b := by
  rw [tap_eq,run]
  exact (queue n j h).next

theorem begin_at (n : Nat) (k : Kind) :
    At (CTS.initial program (input n k)) (run (seed n k) 9) := by
  have d : 0<loops n := by unfold loops;omega
  have f : input n k=false::true::false::left n k 0 := by
    rw [input,left,Nat.sub_zero]
    generalize loops n=m at *
    cases m with
    | zero => omega
    | succ m => rfl
  rw [f]
  exact .pre0 n k 0 d

theorem opened (n : Nat) (k : Kind) :
    At (state 0 (tail k)) (run (seed n k) (start n 0)) := by
  cases k with
  | none => exact .stop0 _
  | some b => exact .send n b 0 (fun _ => rfl)

theorem handoff (h : i<loops n) (k : Kind) :
    At (state 0 (left n k i)) (run (seed n k) (stamp (i+1))) := by
  by_cases p : i+1=loops n
  · rw [p,left,show loops n-i-1=0 by omega,pad]
    exact opened ..
  have e : left n k i=false::true::false::left n k (i+1) := by
    rw [left,left,show loops n-i-1=loops n-(i+1)-1+1 by omega,pad]
  rw [e]
  exact .pre0 n k (i+1) (by omega)

theorem silent (n : Nat) (k : Kind) (h : t<turn n+15) :
    ¬detector.fires (run (seed n k) t) := by
  rcases k with _|(_|_)
  · rw [seed,if_neg (by decide),Stop.fires]
    exact (short_first n).2 _ h
  · rw [seed,if_neg (by decide),Stop.fires]
    exact (long_first n).2 _ (by omega)
  exact fun e => no_hit _ ⟨_,e⟩

theorem calm (k : Kind) (h : t+s≤turn n+15) : Quiet (run (seed n k) t) s := by
  intro i e
  rw [←run_add]
  exact silent _ _ (by omega)

theorem silent_run (n j t : Nat) (b : Bool) (l : b=false → j=0)
    (d : t≤start n j+1) :
    Quiet (run (seed n (some b)) t) 1 := by
  cases b
  · apply calm
    rw [turn_start]
    rw [l rfl] at d
    omega
  intro k _ h
  exact no_hit n ⟨t+k,by rwa [run_add]⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
