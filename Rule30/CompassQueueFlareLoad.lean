import Rule30.CompassQueueFlareRounds

/-! A finite patch on the period-143 exterior with an arbitrary
dyadic header period. Every tap on this modified board is available
to the moving reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
open Fast (Top Clock)
open Pulse (Word)
open Ruler (frame)

def install (n y : Nat) : Row := fun i =>
  if i<site n then bit (47+(i-site n)) else y.testBit (i-site n).toNat

def left : Period where
  bits := List.ofFn fun i : Fin 143 => bit (46-↑i.val)
  positive := by rw [List.length_ofFn];decide

def code (n : Nat) (f : Word → Nat) : Encoding where
  left := left
  right := Watched.code.right
  start _ := site n
  data w := List.ofFn fun i : Fin ((f w).log2+1) => (f w).testBit i.val

theorem encoded (n : Nat) (f : Word → Nat) (w : Word) :
    (code n f).row w=install n (f w) := by
  funext i
  rw [Encoding.row,install]
  dsimp only [code]
  split
  · simp only [left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i h
  rw [List.length_ofFn] at h
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))]
  simp [Watched.code,Period.read]

theorem initial (n y : Nat) : Top (install n y) (site n) y := by
  intro i
  rw [install,if_neg (by omega),show (site n+↑i-site n).toNat=i by omega]

theorem base (n y : Nat) : Base (install n y) (site n) 47 := by
  intro i hi
  rw [install,if_pos hi]

theorem armed (n : Nat) {y : Nat} (g : y%16=8) : Armed (install n y) (site n) := by
  exact ⟨base n y,(packed (initial n y) 4).trans g⟩

def clock (n y k r E : Nat)
    (b : ∀ i≥site n+↑r, frame (install n y) (2^k) i=install n y i) : Clock where
  x := install n y
  d := site n+↑r
  P := 2^k
  E := E
  H := b
  B j := (site n+↑r-inspect (site n) (2^(k+j))).toNat
  L j := by
    have s := interior (site n) (2^(k+j))
    rw [←Nat.pow_add,show site n+↑r-↑(site n+↑r-inspect (site n) (2^(k+j))).toNat=
      inspect (site n) (2^(k+j)) by omega]
    exact (base n y).changed _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
