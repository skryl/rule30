import Rule30.CompassBellApertureSevenSoundPortRivetFreeRun

/-! The entire input is copied literally to the east starting
at site two. Site one is false. There are no input-dependent
edits on the western side. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def install (f : Nat → Bool) : Row := fun i=>
  if i≤0 then Loop.base i else f (i-1).toNat

def seed (w : List Bool) := install (paper (false::w))

def patch (w : List Bool) :=
  List.ofFn fun j : Fin (4048+w.length) => seed w (-4046+↑j.val)

def code : Encoding where
  left := Loop.outside
  right := ⟨[false],by decide⟩
  start _ := -4046
  data := patch

theorem enter {f : Nat → Bool} (h : f 0=false) : Entry (install f) := by
  refine ⟨?_,h⟩
  intro i
  rw [install,if_pos (by omega),Loop.admitted.1]

theorem armed (w : List Bool) : Entry (seed w) := enter rfl

theorem literal (w : List Bool) (i : Nat) : seed w (2+↑i)=paper w i := by
  rw [seed,install,if_neg (by omega),show ((2:Int)+↑i-1).toNat=i+1 by omega]
  simp [paper]

theorem encoded (w : List Bool) : code.row w=seed w := by
  funext i
  rw [Encoding.row]
  simp only [code,patch,List.length_ofFn]
  split
  · rename_i l
    rw [Loop.exterior,seed,install,if_pos (by omega)]
    congr 1
    omega
  next h =>
    split
    · rw [List.get_eq_getElem,List.getElem_ofFn,
        show (-4046:Int)+↑(i- -4046).toNat=i by omega]
    next l =>
      rw [seed,install,if_neg (by omega),paper,List.getElem?_eq_none (by simp;omega)]
      simp [Period.read]

def packed (z : Nat) := install z.testBit
def bits (z k : Nat) := List.ofFn fun i : Fin k=>z.testBit (i.val+1)

theorem unpack {z k : Nat} (lo : z.testBit 0=false) (hi : z<2^(k+1)) :
    code.row (bits z k)=packed z := by
  rw [encoded,seed,packed]
  apply congrArg install
  funext i
  cases i with
  | zero => exact lo.symm
  | succ i =>
    simp only [paper,List.getElem?_cons_succ,bits]
    by_cases a : i<k
    · simp [List.getElem?_eq_getElem (show i<(List.ofFn
        (fun j : Fin k=>z.testBit (j.val+1))).length by simpa)]
    have b := Nat.testBit_mod_two_pow z (k+1) (i+1)
    rw [Nat.mod_eq_of_lt hi,decide_eq_false (show ¬i+1<k+1 by omega),Bool.false_and] at b
    rw [List.getElem?_eq_none (by simp;omega),b]
    rfl

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
