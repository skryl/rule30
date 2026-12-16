import Rule30.CyclicScanCountStore

/-! Fit one pair into every tenth Echo address, with time to finish all scans on the length-only runway. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Echo (Motion Record rayAt startAt tap)

def slots (k m : Nat) := 10*(k*m)+10*m
def shift (k m : Nat) := 6936+6970*(m+k*m)+7140*(m*m)
def field (k : Nat) (w : Input) :=
  (Balance.code (w.length+1)).row (bits k w)
def motion (k : Nat) (w : Input) : Motion := run (run (field k w) (shift k w.length))
def center (k m i : Nat) := rayAt (-518) (slots k m) (10*(k*m)) (10*i)
def via (k m i : Nat) := blanks k m+m*m+17*i

theorem physical (k : Nat) (v : List Bool) (t : Nat) :
    motion k (encode v) t=run ((code k).row v) (shift k (encode v).length+t) := by
  rw [encoded,run_add]
  rfl

theorem position (k m i : Nat) :
    top (width k m) (via k m i)-578+↑(shift k m)=center k m i := by
  unfold top width via blanks shift center rayAt startAt tap slots
  omega

theorem timeLeft (k m i : Nat) (l : i<m) :
    shift k m+Echo.limit (slots k m) (10*(k*m)+10*i)<68+714*(10*via k m i+9) := by
  unfold shift Echo.limit tap via blanks slots
  omega

theorem index (k : Nat) (w u : Input) (p : Pair) (v : Input) (e : w=u++p::v) :
    ∃ a b : List Bool, bits k w=a++p.1::p.2::b ∧ a.length=via k w.length u.length := by
  refine ⟨lead k w++u.flatMap block,List.replicate 15 false++v.flatMap block,?_,?_⟩
  · rw [bits,e,List.flatMap_append,List.flatMap_cons,block,List.append_assoc]
    rfl
  rw [List.length_append,leadSize,(packSize _).1];rfl

theorem recorded (k : Nat) (w u : Input) (p : Pair) (v : Input) (e : w=u++p::v) :
    Record (motion k w) (center k w.length u.length)
      (Echo.limit (slots k w.length) (10*(k*w.length)+10*u.length)) p := by
  intro t q d f
  obtain ⟨a,b,r,s⟩ := index k w u p v e
  have l := timeLeft k w.length u.length (by simp [e])
  have z := reserve (w.length+1) a b p (shift k w.length+t) q (by omega)
    (by unfold shift;omega)
  dsimp only at z
  rw [←r,(size _ _).1,s] at z
  have y := position k w.length u.length
  unfold motion field
  rw [←run_add]
  constructor <;> intro i hi
  · have a1 := z.1 i hi
    rw [frame] at a1
    exact Eq.trans (congrArg _ (by omega)) a1
  have b1 := z.2 i hi
  rw [frame] at b1
  exact Eq.trans (congrArg _ (by omega)) b1

end Rule30.CyclicScan.Count
