import Rule30.WatchHeadSplitHeader

/-!
An application to repeated unit transfers. The total s is stored in
the header. The two amounts share the low word and one direction bit.
Reaching zero reverses the roles without changing either amount.
There can be padding launches after a reversal.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

structure State where
  x : Nat
  y : Nat
  back : Bool
  deriving DecidableEq

def place (d : Bool) (u v : Nat) : State :=
  if d then ⟨v,u,d⟩ else ⟨u,v,d⟩

def State.available (a : State) := if a.back then a.y else a.x
def State.turn (a : State) : State := ⟨a.x,a.y,!a.back⟩
def State.mirror (a : State) : State := ⟨a.y,a.x,!a.back⟩
def State.send (a : State) : State :=
  if a.back then ⟨a.x+1,a.y-1,a.back⟩ else ⟨a.x-1,a.y+1,a.back⟩

def distribute (s t : Nat) (d : Bool) := place d (min s t) (s-min s t)
def state (k s n : Nat) := distribute s (low k n) (direction k n)

def read (k : Nat) (x : Row) : State :=
  let s := total k x
  let e := source k s
  distribute s (readLow e k x) (readDirection e k x)

def readLaps (k w : Nat) (x : Row) :=
  readHigh (source k (total k x)) k (w+1) x / 2

theorem read_exact {k s : Nat} (sm : s<size k) (n : Nat) :
    read k ((source k s).install n) = state k s n := by
  unfold read
  rw [total_read sm]
  dsimp only
  rw [(reading _ _ _).1,(reading _ _ _).2]
  rfl

theorem lap_count {k s : Nat} (sm : s<size k) (n w : Nat) :
    readLaps k w ((source k s).install n) = laps k n % 2^w := by
  rw [readLaps,total_read sm,(decoded _ _ _ _).2,show 2^(w+1)=2*2^w from Nat.pow_succ',
    Nat.mod_mul_right_div_self]
  rfl

theorem balances (k s n : Nat) :
    let st := state k s n
    st.x+st.y=s ∧ st.available=min s (low k n) ∧ st.back=direction k n := by
  simp only [state,distribute,place,State.available]
  split <;> simp_all <;> omega

theorem exhausted {s : Nat} (ps : 0<s) (k n : Nat) :
    (state k s n).available=0 ↔ low k n=0 := by
  rw [(balances k s n).2.1]
  omega

theorem submitted {s : Nat} (ps : 0<s) {k : Nat} (sm : s<size k) (n : Nat) :
    let e := source k s
    let x := e.install n
    (read k x).available=0 ↔ Reaches x e.site (e.distance k) := by
  dsimp only
  rw [read_exact sm,exhausted ps,reach]

private theorem swap (s : Nat) (d : Bool) :
    distribute s s (!d) = (distribute s 0 d).turn := by
  cases d <;> simp [State.turn,distribute,place]

private theorem unit (s t : Nat) (d : Bool) (h : 0<t) (u : t≤s) :
    distribute s (t-1) d = (distribute s t d).send := by
  cases d <;> simp [State.send,distribute,place,Nat.min_eq_right u,
    Nat.min_eq_right (show t-1≤s by omega)] <;> omega

theorem transition {k s : Nat} (ps : 0<s) (sm : s<size k) (n : Nat) :
    let a := state k s n
    state k s (n+1) =
      if a.available=0 then a.turn else if s<low k n then a else a.send := by
  dsimp only
  simp only [exhausted ps]
  unfold state
  rw [(move k n).1,(command k n).1]
  by_cases z : low k n=0
  · rw [z,if_pos rfl,if_pos rfl,if_pos rfl]
    have g : ∀ d, distribute s (size k-1) d = distribute s s d := by
      intro d
      simp [distribute,Nat.min_eq_left (show s≤size k-1 by omega)]
    rw [g,swap]
  rw [if_neg z,if_neg z,if_neg z]
  by_cases a : s<low k n
  · rw [if_pos a]
    simp only [distribute,Nat.min_eq_left (Nat.le_of_lt a),
      Nat.min_eq_left (show s≤low k n-1 by omega)]
  rw [if_neg a]
  exact unit _ _ _ (by omega) (by omega)

theorem on_row {k s : Nat} (ps : 0<s) (sm : s<size k) (n : Nat) :
    let e := source k s
    let x := e.install n
    let a := read k x
    let b := read k (frame x e.period)
    b = if a.available=0 then a.turn else if s<readLow e k x then a else a.send := by
  dsimp only
  rw [Train.increment,read_exact sm,read_exact sm,(reading _ _ _).1]
  exact transition ps sm n

theorem reflection (k s n : Nat) :
    state k s (n+size k) = (state k s n).mirror := by
  rw [state,state,(reverse k n).1,(reverse k n).2]
  cases direction k n <;> rfl

end Rule30.HeadSplit
