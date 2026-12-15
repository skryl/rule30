import Rule30.CompassBellCrestTempoFieldCarryHeadsInput

/-! The first and second real launches coincide with consecutive
source steps. All source steps have strictly positive durations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

def pace : Word → Bool → Nat → Nat
  | [],a,t => if t≤3 then 1097+t else 1096+delay a+t
  | b::w,a,t =>
    if t<(piece b).length then (if t=0 then 1100 else 1099+delay a+t)
    else 1668+pace w (a^^b) (t-(piece b).length)
def stamp (w : Word) (i : Nat) :=
  if i<begin w then i else time (feed w [])+pace w false (i-begin w)
def scene (w : Word) (i : Nat) := run (seed w) (stamp w i)

theorem size (b : Bool) : 16≤(piece b).length ∧ (piece b).length≤32 := by
  cases b <;> decide

theorem late (w : Word) (a : Bool) (i : Nat) : 1097≤pace w a i := by
  have := date a
  cases w <;> rw [pace] <;> repeat' first | omega | split

theorem later (w : Word) (a : Bool) (i : Nat) : pace w a i<pace w a (i+1) := by
  have d := date a
  induction w generalizing a i with
  | nil => rw [pace,pace];split <;> split <;> omega
  | cons b w ih =>
    rw [pace,pace]
    by_cases h : i+1<(piece b).length
    · rw [if_pos (by omega),if_pos h];split <;> split <;> omega
    rw [if_neg h]
    split
    · have := size b
      split <;> omega
    rw [show i+1-(piece b).length=(i-(piece b).length)+1 by omega]
    exact Nat.add_lt_add_left (ih _ _ (date _)) _

theorem succession (w : Word) (i : Nat) : stamp w i<stamp w (i+1) := by
  rw [stamp,stamp]
  by_cases h : i+1<begin w
  · rw [if_pos (by omega),if_pos h];omega
  rw [if_neg h]
  split
  · have := late w false (i+1-begin w)
    have := enough w
    omega
  rw [show i+1-begin w=i-begin w+1 by omega]
  exact Nat.add_lt_add_left (later _ _ _) _

theorem increasing (w : Word) {i j : Nat} (h : i<j) : stamp w i<stamp w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases l : i<j
    · exact Nat.lt_trans (ih l) (succession w j)
    rw [show i=j by omega]
    exact succession _ _

theorem across (u v : Word) (a : Bool) (t : Nat) :
    pace (u++v) a ((u.flatMap piece).length+t)=1668*u.length+pace v (a^^parity u) t := by
  induction u generalizing a with
  | nil => simp [parity]
  | cons b u ih =>
    rw [List.flatMap_cons,List.length_append,List.cons_append,pace,if_neg (by omega),
      show (piece b).length+(u.flatMap piece).length+t-(piece b).length=
        (u.flatMap piece).length+t by omega,
      ih,List.length_cons,parity,Bool.xor_assoc]
    omega

theorem offset (u v : Word) (k : Nat) :
    let w := u++v
    stamp w (command w u+k)=time (feed w u)+pace v (parity u) k := by
  dsimp only [command]
  rw [stamp,if_neg (by omega),show begin (u++v)+(u.flatMap piece).length+k-begin (u++v)=
    (u.flatMap piece).length+k by omega,across,Bool.false_xor,timeFor (u++v) u]
  omega

theorem hits (u v : Word) (b : Bool) :
    let w := u++b::v
    stamp w (command w u)=time (feed w u)+1100 ∧
    stamp w (command w u+1)=time (feed w u)+1100+delay (parity u) := by
  have := size b
  dsimp only
  rw [offset u (b::v) 1]
  have q := offset u (b::v) 0
  dsimp only at q
  rw [Nat.add_zero,pace,if_pos (by omega),if_pos rfl] at q
  rw [q,pace,if_pos (by omega),if_neg (by decide)]
  exact ⟨rfl,by omega⟩

theorem sentinel (w : Word) :
    stamp w (command w w+3)=time (feed w w)+1100 ∧
    stamp w (probe w)=time (feed w w)+1100+delay (parity w) := by
  have g := offset w [] 3
  have h := offset w [] 4
  dsimp only at g h
  rw [List.append_nil,pace,if_pos (by decide)] at g
  rw [List.append_nil,pace,if_neg (by decide)] at h
  rw [probe,g,h]
  exact ⟨rfl,by omega⟩

theorem beforeDeadline (w : Word) : stamp w (probe w)<deadline w := by
  rw [(sentinel w).2]
  have p := Phase.beforeDeadline (prep w)
  rw [Phase.sentinel,answer] at p
  exact p

theorem starts (w : Word) : scene w 0=seed w := by
  rw [scene,stamp,if_pos (by unfold begin first;omega),run]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
