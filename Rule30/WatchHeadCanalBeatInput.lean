import Rule30.WatchHeadCanalBeatGate

/-! A finite western strip from the deadline. The positive
sites are a literal input word, independent of that strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)

def width (n : Nat) := 1+46*((n+31)/4)
def start (n : Nat) := (1:Int)-↑(width n)

def board (n : Nat) (s : List Nat) : Row := fun i =>
  if i≤0 then prepare (setup n) (-i).toNat else decide ((i-1).toNat∈s)

abbrev Arg := List Bool
def encode (time : Arg → Nat) (requests : Arg → List Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := start (time w)
  data w := List.ofFn fun i : Fin (width (time w)+Gap.fence (requests w)) =>
    board (time w) (requests w) (start (time w)+↑i.val)

variable {n k : Nat} {s : List Nat}

theorem loaded (n : Nat) (s : List Nat) : Origin (board n s) n := by
  intro i
  rw [board,if_pos (by omega),show (- -↑i:Int).toNat=i by omega]

theorem mounted (f : Arg → Nat) (g : Arg → List Nat) (w : Arg)
    (q : f w%36=21) : (encode f g).row w=board (f w) (g w) := by
  have a : Match (prepare (setup (f w))) (width (f w)) 0 1 := by
    have v := fixed (setup (f w)) (by rw [capacity];omega)
    rw [capacity] at v;exact v
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  by_cases l : i<start (f w)
  · rw [if_pos l,wall_read,board,if_pos (by unfold start width at l;omega),
      show (-i).toNat=width (f w)+(start (f w)-i-1).toNat by unfold start at *;omega,a]
  rw [if_neg l]
  split
  · rw [show start (f w)+↑(i-start (f w)).toNat=i by omega]
  rename_i h
  have u : ↑(Gap.fence (g w))<i := by unfold start at *;omega
  have m : (i-1).toNat∉g w := fun e => by have := Gap.small e;omega
  rw [board,if_neg (by omega)]
  simp [Period.read]
  simpa using m

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
