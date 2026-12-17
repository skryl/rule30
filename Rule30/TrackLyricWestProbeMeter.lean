import Rule30.TrackLyricWestProbe

/-! A self-delimiting finite state for the diagonal after initialization.
Retain entries through the last nonblank pair, and inspect one more
position on the next sweep. The support bound for each update comes
from the preceding state, without querying the elapsed tick. -/
namespace Rule30.TrackLyric.West.Probe
set_option Elab.async false
set_option maxHeartbeats 1300000

def top (v : Slice) : Nat → Nat
  | 0 => 0
  | d+1 => if v (d+1)=blank then top v d else d+1

structure Meter where
  high : Nat
  data : Slice

def prepare (s : Nat → Pair) (t : Nat) : Meter :=
  ⟨top (record s t) t,record s t⟩
def push (z : Pair) (a : Meter) : Meter :=
  let v := sweep z a.data
  ⟨top v (a.high+1),v⟩
def meter (s : Nat → Pair) (start : Nat) : Nat → Meter
  | 0 => prepare s start
  | n+1 => push (s (start+n+1)) (meter s start n)

def size (t m : Nat) := (t+m+1)/2

variable {m t n d : Nat} {x : Row} {v : Slice}

theorem top_at (a : v d≠blank) (u : ∀j,d<j → v j=blank) (g : d≤n) :
    top v n=d := by
  induction g with
  | refl =>
    cases d with
    | zero => rfl
    | succ d => rw [top,if_neg a]
  | @step k h ih => rw [top,if_pos (u (k+1) (Nat.lt_succ_of_le h)),ih]

theorem bound (e : Center.Edge x (-↑m)) (j : Nat) (a : size t m<j) :
    record (signal x) t j=blank := by
  unfold size at a
  exact beyond e (by omega)

theorem occupied (e : Center.Edge x (-↑m)) (a : m≤t) :
    record (signal x) t (size t m)≠blank := by
  rw [raw x (by unfold size;omega)]
  intro g
  let d := size t m
  have y := (e.after (t-d)).1
  have h : 2*d=t+m ∨ 2*d=t+m+1 := by unfold d size;omega
  rcases h with h|h
  · have u : run x (t-d) (-↑d)=false := congrArg Prod.fst g
    rw [show -↑d=-(↑m:Int)-↑(t-d:Nat) by unfold d size at *;omega,y] at u
    contradiction
  have u : run x (t-d) (-↑d+1)=false := congrArg Prod.snd g
  rw [show -↑d+1=-(↑m:Int)-↑(t-d:Nat) by unfold d size at *;omega,y] at u
  contradiction

theorem streaming (e : Center.Edge x (-↑m)) (a : m≤t) (n : Nat) :
    meter (signal x) t n=⟨size (t+n) m,record (signal x) (t+n)⟩ := by
  induction n with
  | zero =>
    rw [meter,prepare,top_at (occupied e a) (bound e) (by unfold size;omega)]
    rfl
  | succ n ih =>
    rw [meter,ih,push,←onward e (by omega)]
    change (⟨top (record (signal x) (t+n+1)) (size (t+n) m+1),record (signal x) (t+n+1)⟩ : Meter)=_
    rw [top_at (occupied e (show m≤t+n+1 by omega)) (bound e)
      (show size (t+n+1) m≤size (t+n) m+1 by unfold size;omega),Nat.add_assoc]

theorem finite (e : Center.Edge x (-↑m)) (a : m≤t) (n j : Nat)
    (l : (meter (signal x) t n).high<j) :
    (meter (signal x) t n).data j=blank := by
  rw [streaming e a] at l ⊢
  exact bound e j l

end Rule30.TrackLyric.West.Probe
