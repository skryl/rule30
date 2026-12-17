import Rule30.BobbinLogicQuotientBank

/-! Calibrate the surviving quotient and one marker. The selected
value chooses the very first high of the next generated queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
set_option Elab.async false

/-- How many threes occur in the short remainder, modulo five. -/
def offset (d : Digit) : Digit := if d=3 then 4 else 0

/-- Offset of the first child of the two-high marker. -/
def bump (q : Digit) : Digit := [1,3,2,0,2][q.val]!

def bias (q d : Digit) := 0 - (q + offset d + bump q)
def address (o j : Digit) := 1 - o - j
def layout (o : Digit) (f : Words) (j : Digit) :=
  let d := address o j
  f d + (bias (o+d) d).val

theorem calibration (o d : Digit) (f : Words) :
    o+d+offset d+phase (layout o f (1-(o+d)))+bump (o+d) = phase (f d) := by
  have a (x y : Digit) : address x (1-(x+y)) = y := by decide +revert
  have b (x : Nat) (y : Digit) : phase (x+y.val) = phase x+y :=
    Fin.ext (Nat.mod_add_mod _ _ _).symm
  have c (p r m : Digit) : p+offset r+(m+bias p r)+bump p=m := by decide +revert
  simp only [layout,a,b,c]

theorem advance (p : Digit) (m : Nat) : (send p (register m)).write=p := by
  have c (q : Digit) : (send q cell).write=q := by decide +revert +kernel
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [register,rep,send.append,c]
    exact ih

theorem remainder (p : Digit) (n : Nat) :
    (send p (output n).ones).write=p+offset (phase n) := by
  have e (q d : Digit) :
      (send q (cell.take (5*d.val))).write=q+offset d := by decide +revert +kernel
  change (send p (register (n/5) ++ cell.take (5*(phase n).val))).write=_
  rw [send.append,advance]
  exact e p _

def tip (q : Digit) : Tape := [q+2,q+3]

theorem marker (q p : Digit) :
    (send p (tip q)).ones.head?=some (p+bump q) := by decide +revert +kernel

/-- The write cursor has already received exactly one bank. -/
theorem contact (q : Digit) (n : Nat) (g : Words) :
    let s := turn ⟨q,[4] ++ (output n).ones ++ row q g⟩
    s.write=q+offset (phase n)+phase (g (1-q)) ∧ ∃w,s.ones=tip q ++ w := by
  dsimp only [turn]
  have e (p : Digit) : send p [4]=⟨p,tip p⟩ := by decide +revert
  rw [List.append_assoc,send.append,e,send.append,remainder]
  exact ⟨selected (q+offset (phase n)) q g,_,rfl⟩

theorem read (k n : Nat) (f : Words) :
    let u := result k n [4] (banks [3] (layout (origin k) f))
    (turn (turn u)).ones.head? = some (phase (f (phase n))) := by
  dsimp only [result]
  rw [print]
  let q := select k n
  let g := layout (origin k) f
  let s := turn ⟨q,[4] ++ (output n).ones ++ row q g⟩
  obtain ⟨a,w,b⟩ := contact q n g
  change (send s.write s.ones).ones.head? = _
  rw [show s.ones=tip q++w from b,send.append]
  change ((send s.write (tip q)).ones ++ _).head? = _
  rw [List.head?_append,marker]
  change some (s.write+bump q) = _
  rw [show s.write=_ from a]
  exact congrArg some (calibration _ _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
