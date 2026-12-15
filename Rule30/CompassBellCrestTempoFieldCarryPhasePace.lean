import Rule30.CompassBellCrestTempoFieldCarryPhaseInput

/-! At each generated block and at the generated terminal probe
the source step coincides with the real second Queue launch. Inside
a block the intermediate source steps use successive ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def pace : Word → Bool → Nat → Nat
  | [],a,t => 1097+delay a+t
  | b::w,a,t =>
    if t<(piece b).length then 1100+delay a+t
    else 1668+pace w (a^^b) (t-(piece b).length)

def stamp (w : Word) (i : Nat) :=
  if i<firstPass w then i else 1668*(w.length/128)+pace w false (i-firstPass w)
def scene (w : Word) (i : Nat) := run (seed w) (stamp w i)

theorem late (w : Word) (a : Bool) (i : Nat) : 1098≤pace w a i := by
  have := date a
  cases w <;> rw [pace] <;> first | omega | split <;> omega

theorem later (w : Word) (a : Bool) (i : Nat) : pace w a i<pace w a (i+1) := by
  induction w generalizing a i with
  | nil => rw [pace,pace];omega
  | cons b w ih =>
    rw [pace,pace]
    by_cases h : i+1<(piece b).length
    · rw [if_pos (by omega),if_pos h];omega
    rw [if_neg h]
    split
    · have := pieceSize b
      have := date a
      omega
    rw [show i+1-(piece b).length=(i-(piece b).length)+1 by omega]
    exact Nat.add_lt_add_left (ih _ _) _

theorem succession (w : Word) (i : Nat) : stamp w i<stamp w (i+1) := by
  rw [stamp,stamp]
  by_cases h : i+1<firstPass w
  · rw [if_pos (by omega),if_pos h];omega
  rw [if_neg h]
  split
  · have := late w false (i+1-firstPass w)
    unfold firstPass at *
    omega
  rw [show i+1-firstPass w=i-firstPass w+1 by omega]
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
    pace (u++v) a ((chunks u).length+t)=1668*u.length+pace v (a^^parity u) t := by
  induction u generalizing a with
  | nil => simp [chunks,parity]
  | cons b u ih =>
    rw [chunks,List.length_append,List.cons_append,pace,if_neg (by omega),
      show (piece b).length+(chunks u).length+t-(piece b).length=(chunks u).length+t by omega,
      ih,List.length_cons,parity,Bool.xor_assoc]
    omega

theorem afterFirst (w : Word) (t : Nat) :
    stamp w (firstPass w+t)=1668*(w.length/128)+pace w false t := by
  rw [stamp,if_neg (by omega),Nat.add_sub_cancel_left]

theorem hits (u v : Word) (b : Bool) :
    let w := u++b::v
    stamp w (command w u)=time (leading w u)+1100+delay (parity u) := by
  dsimp only [command]
  have q := across u (b::v) false 0
  rw [Nat.add_zero,Bool.false_xor,pace,if_pos (by have := pieceSize b;omega)] at q
  rw [afterFirst,q]
  simp only [time,leading,padding,cards,List.length_append,List.length_map,
    List.length_replicate]
  omega

theorem sentinel (w : Word) :
    stamp w (probe w)=time (leading w w)+1100+delay (parity w) := by
  have q := across w [] false 3
  rw [List.append_nil,Bool.false_xor,pace] at q
  rw [probe,command,Nat.add_assoc,afterFirst,q]
  simp only [time,leading,padding,cards,List.length_append,List.length_map,
    List.length_replicate]
  omega

theorem beforeDeadline (w : Word) : stamp w (probe w)<deadline w := by
  rw [sentinel,deadline,dateAt,endDeck,List.length_append,time]
  have := date (parity w)
  rw [show [last].length=1 by rfl]
  omega

theorem starts (w : Word) : scene w 0=seed w := by
  rw [scene,stamp,if_pos (by unfold firstPass;omega),run]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
