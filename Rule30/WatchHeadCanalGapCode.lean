import Rule30.WatchHeadCanalGapBlock

/-! A patch between the 533-cell western clock and a blank
east. Each candidate tick a uses just the literal cell a+1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)

def board (n : Nat) (s : List Nat) : Row := fun i =>
  if i≤0 then wind n (-i).toNat else decide ((i-1).toNat∈s)

def fence : List Nat → Nat
  | [] => 0
  | k::ks => max (k+1) (fence ks)

def size (n : Nat) := 41*(n+37)
def start (n : Nat) := (1:Int)-↑(size n)

abbrev Arg := List Bool
def encode (time : Arg → Nat) (requests : Arg → List Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := start (time w)
  data w := List.ofFn fun i : Fin (size (time w)+fence (requests w)) =>
    board (time w) (requests w) (start (time w)+↑i.val)

variable {k n : Nat} {s : List Nat}

theorem small (h : k∈s) : k<fence s := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    rw [fence]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := ih e;omega

theorem mounted (f : Arg → Nat) (g : Arg → List Nat) (w : Arg) :
    (encode f g).row w=board (f w) (g w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  by_cases l : i<start (f w)
  · have z : i≤0 := by unfold start size at l;omega
    rw [if_pos l,wall_read,board,if_pos z,
      show (-i).toNat=41*(f w+37)+(start (f w)-i-1).toNat by unfold start size at *;omega,
      settles]
  rw [if_neg l]
  split
  · rw [show start (f w)+↑(i-start (f w)).toNat=i by omega]
  rename_i h
  have u : ↑(fence (g w))<i := by unfold start at *;omega
  have m : (i-1).toNat∉g w := fun e => by have := small e;omega
  rw [board,if_neg (by omega)]
  simp [Period.read]
  simpa using m

theorem loaded (n : Nat) (s : List Nat) : Origin (board n s) n := by
  intro i
  rw [board,if_pos (by omega),show (- -↑i:Int).toNat=i by omega]
  rfl

theorem bitAt (n k : Nat) (s : List Nat) :
    board n s (1+↑k)=true ↔ k∈s := by
  rw [board,if_neg (by omega),show ((1:Int)+↑k-1).toNat=k by omega,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
