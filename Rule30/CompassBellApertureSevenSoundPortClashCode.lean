import Rule30.CompassBellApertureSevenSoundPortClashPin

/-! Independent finite fields with optional fixed padding.
The installer accepts separate maps into the two lane lengths. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (east eastern rightSize rightTail)

def first (r : Nat) : Int := 1-↑(leftSize r)
def leftPatch (r m : Nat) := List.ofFn fun i : Fin (leftSize r)=>west m (first r+↑i.val)
def patch (r s m n : Nat) := leftPatch r m ++ eastern s n

def layout (size count : List Bool → Nat × Nat) : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start w := first (size w).1
  data w := patch (size w).1 (size w).2 (count w).1 (count w).2

def code (count : List Bool → Nat × Nat) := layout count count

variable {m n r s : Nat} {i : Int} {w : List Bool}

theorem tail (h : m≤r) : Lower (west m) (-↑(leftSize r)) 0 := by
  have a := lowerMany (leftTail m) (1677*(r-m))
  rw [show -↑(leftSize m)-(41:Int)*↑(1677*(r-m):Nat)= -↑(leftSize r) by unfold leftSize;omega] at a
  exact a.phase (by omega)

theorem encoded (size count : List Bool → Nat × Nat) (e : size w=(r,s))
    (f : count w=(m,n)) (h : m≤r) (l : n≤s) : (layout size count).row w=row m n := by
  funext i
  rw [Encoding.row]
  simp only [layout,f,e,patch,leftPatch,eastern,List.length_append,List.length_ofFn]
  by_cases a : i<first r
  · have b := tail h (first r-i-1).toNat
    rw [show -↑(leftSize r)-↑(first r-i-1).toNat=i by unfold first at *;omega] at b
    rw [if_pos a,wall_read,(sides m n).1 _ (by unfold first at a;omega),b]
  rw [if_neg a]
  split
  · rename_i u
    rw [List.get_eq_getElem]
    simp only [f,e]
    by_cases b : i≤0
    · rw [List.getElem_append_left (by simp only [List.length_ofFn,f,e];unfold first at *;omega),
        List.getElem_ofFn,(sides m n).1 _ b,show first r+↑(i-first r).toNat=i by omega]
    rw [List.getElem_append_right (by simp only [List.length_ofFn,f,e];unfold first at *;omega),
      List.getElem_ofFn]
    simp only [List.length_ofFn,f,e,(sides m n).2 i (by omega),
      show (1:Int)+↑((i-first r).toNat-leftSize r:Nat)=i by unfold first at *;omega]
  next g =>
    rw [(sides m n).2 _ (by unfold first at *;omega),
      Meet.rightTail n (by unfold first rightSize at *;omega)]
    simp [Period.read]

theorem installed (count : List Bool → Nat × Nat) (w : List Bool) :
    (code count).row w=row (count w).1 (count w).2 :=
  encoded count count rfl rfl (by omega) (by omega)

theorem states (r k : Nat) (initial : Fin k) (read : Fin k → Bool → Fin k)
    (accept : Fin k → Bool)
    (ok : ∀m≤r,∀n≤r,
      accept ((patch r r m n).foldl read initial)=true ↔
      Sound.alarmBit.eventually (row m n)) : r+1≤k := by
  let f (i : Nat) := (leftPatch r i).foldl read initial
  have g (i j : Nat) (h : i≤r) (l : j≤r) :
      accept ((eastern r j).foldl read (f i))=true ↔ i≠j := by
    have a := ok i h j l
    rw [patch,List.foldl_append,exact] at a
    exact a
  apply Triad.numbers (fun i=>(f i).val) _ _ (fun i _=>(f i).isLt)
  intro i j h l e
  have z : f i=f j := Fin.ext e
  apply Classical.byContradiction
  intro a
  have b := (g i j (by omega) (by omega)).mpr a
  rw [z] at b
  exact (g j j (by omega) (by omega)).mp b rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
