import Rule30.CopperPadClock

/-! A uniform finite patch between fixed periodic backgrounds.
Only the input length determines the support and the inverse
preparation. The second symbol is copied literally to a single site. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Pulse (Word)

def size (w : Word) := (w.length-106)/2
def select (w : Word) := (w.drop 1).headD false
def floor (n : Nat) := west n-41*9
def width (n : Nat) := (roof n-floor n).toNat

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := floor (size w)+1
  data w := List.ofFn fun i : Fin (width (size w)) =>
    start (size w) (select w) (floor (size w)+1+↑i.val)

def detector : Detector where
  start := 0
  pattern := List.ofFn fun i : Fin 9 => (0x1b6:Nat).testBit i.val
  nonempty := by decide

variable (n : Nat) (b : Bool)

theorem phaseZero : Lower (start n b) (floor n) 0 :=
  (Coupler.downstream (left n b) 9).phase (by decide)

theorem counted : size (input n b)=n := by
  rw [size,input,List.length_cons,List.length_cons,zeros,List.length_replicate]
  omega

theorem installed : encoding.row (input n b)=start n b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  simp only [counted,show select (input n b)=b from rfl]
  by_cases h : i≤floor n
  · rw [if_pos (by omega),wall_read]
    have z := phaseZero n b (floor n+1-i-1).toNat
    rw [show floor n-↑(floor n+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,counted,show select (input n b)=b from rfl,
      show floor n+1+↑(i-(floor n+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width,counted] at a
  rw [support n b i (by unfold roof pin at a;omega)]
  simp [Period.read]

theorem detects (x : Row) : detector.fires x ↔ alarm x := by
  unfold Detector.fires
  constructor
  · intro h i l
    have z := h ⟨i,by simpa [detector] using l⟩
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn] at z
    exact z.symm
  intro h i
  simp only [detector,List.get_eq_getElem,List.getElem_ofFn]
  exact (h i.val (by simpa [detector] using i.isLt)).symm

theorem encodedPin (i : Int) :
    encoding.row (input n true) i=(encoding.row (input n false) i ^^ decide (i=pin n)) := by
  rw [installed,installed,oneCell]

end Rule30.Copper.Pad
