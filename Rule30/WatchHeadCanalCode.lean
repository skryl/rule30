import Rule30.WatchHeadCanalWitness
import Rule30.WatchEncoding

/-! Input bits are placed literally above the western medium. The
distance parameter translates the installation in units of 41 sites.
No time schedule is included in the patch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Code)

def wall : Period :=
  ⟨List.ofFn fun i : Fin 533 => ground 0 i.val, by rw [List.length_ofFn];omega⟩

theorem wall_read (i : Nat) : wall.read i=ground 0 i := by
  simp only [wall,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,period]

def encode (b : Code Int) (z : Code Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := b w+1
  data w := List.ofFn fun i : Fin ((z w).log2+1) => (z w).testBit i.val

theorem encoded (b : Code Int) (z : Code Nat) (w : List Bool) :
    (encode b z).row w=lay (b w) 0 (z w) := by
  funext i
  rw [Encoding.row,lay]
  dsimp only [encode]
  by_cases h : i≤b w
  · rw [if_pos h,if_pos (by omega),wall_read,show b w+1-i-1=b w-i by omega]
  rw [if_neg h,if_neg (by omega),show i-(b w+1)=i-b w-1 by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i m
  simp only [List.length_ofFn] at m
  rw [Watched.short _ _ (by omega)]
  simp [Period.read]

def site (n : Nat) : Int := 41*↑n

theorem fires {x : Row} {n k : Nat} (f : First x (site n-41*↑n) k) :
    Watched.Control.First x k := by
  rw [site,Int.sub_self] at f
  exact ⟨(atZero _).mpr f.1,fun i h e => f.2 i h ((atZero _).mp e)⟩

theorem absent {x : Row} {n : Nat} (h : Off x (site n)) : ¬Watched.alarm.eventually x := by
  rintro ⟨t,g⟩
  have q := h n t
  rw [site,Int.sub_self] at q
  exact q ((atZero _).mp g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
