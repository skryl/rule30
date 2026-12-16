import Rule30.CopperTwiceMiss

/-! One encoding per program and stride. A common patch between
fixed periodic backgrounds with a single switch for 101 or 1010. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Pulse (Word)

def select (w : Word) := decide (w.length=3)
def floor (n : Nat) := west n-41*9
def width (n : Nat) := (roof n-floor n).toNat

def encoding (q : Setup) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := floor q.wait+1
  data w := List.ofFn fun i : Fin (width q.wait) =>
    start q.wait (select w) (floor q.wait+1+↑i.val)

variable (q : Setup) (b : Bool)

theorem phaseZero (n : Nat) : Lower (start n b) (floor n) 0 :=
  (Coupler.downstream (left n b) 9).phase (by decide)

theorem installed : (encoding q).row (input b)=start q.wait b := by
  have u : select (input b)=b := by cases b <;> rfl
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  simp only [u]
  by_cases h : i≤floor q.wait
  · rw [if_pos (by omega),wall_read]
    have z := phaseZero b q.wait (floor q.wait+1-i-1).toNat
    rw [show floor q.wait-↑(floor q.wait+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,u,
      show floor q.wait+1+↑(i-(floor q.wait+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [support q.wait b i (by unfold roof pin at a;omega)]
  simp [Period.read]

theorem encodedPin (i : Int) :
    (encoding q).row (input true) i=
      ((encoding q).row (input false) i ^^ decide (i=pin q.wait)) := by
  rw [installed,installed,oneCell]

end Rule30.Copper.Twice
