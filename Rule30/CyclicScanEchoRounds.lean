import Rule30.CyclicScanEchoOrder

/-! One stationary column per pass, for every finite number of
passes chosen before launch. All represented letters come from
physical reads. The previous pass ends before the next full write. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

open CyclicBank (move beginTape)

structure Reading where
  site : Int
  write : Nat
  cutoff : Nat
  tape : List Bool
  due : List Nat

def Reading.valid (c : Reading) (y : Motion) :=
  c.due.map (observe y c.site)=c.tape ∧ Ordered (c.write+1) c.cutoff c.due

def read (e : Bool) (y : Motion) (h : Int) (d m : Nat) : Nat → Reading
  | 0 => ⟨startAt h d,27,floorAt (d+m) m,original y h d m,dates y h d m⟩
  | i+1 =>
    let o := (i+1)*m
    ⟨station h d o,fresh (d+m) o,floorAt (d+m) (o+m),
      stored e y h d m o,later e y h d m o⟩

def scan (v : List Bool) (y : Motion) (h : Int) (d : Nat) :=
  read (odd v) y h d (encode v).length

theorem ordered (e : Bool) (y : Motion) (h : Int) (d m i : Nat) :
    let c := read e y h d m
    Ordered ((c i).write+1) (c i).cutoff (c i).due := by
  cases i
  · exact firstOrder y h d m
  exact laterOrder e y h d m _

theorem gap (e : Bool) (y : Motion) (h : Int) (d m i : Nat) :
    let c := read e y h d m
    (c i).cutoff+371=(c (i+1)).write := by
  cases i
  · dsimp only [read]
    rw [show (0+1)*m=m from Nat.one_mul m]
    exact separation _ _
  next i =>
    dsimp only [read]
    rw [Nat.succ_mul (i+1)]
    exact separation _ _

theorem endSite (e : Bool) (y : Motion) (h : Int) (k m : Nat) (l : 0<k) :
    let c := read e y h (k*m) m k
    c.site=h+2 ∧ c.cutoff+113=Gate.stage (k*m+m) := by
  cases k
  · omega
  exact ⟨final _ _,ends _⟩

structure Sequence (v : List Bool) (y : Motion) (h : Int) (k : Nat) : Prop where
  reads : ∀ i, i≤k → (scan v y h (k*(encode v).length) i).valid y
  first : move (beginTape v) v.length=state (odd v)
    (scan v y h (k*(encode v).length) 0).tape
  next : ∀ i, i<k →
    let c := scan v y h (k*(encode v).length)
    move (state (odd v) (c i).tape) (c i).tape.length=state (odd v) (c (i+1)).tape
  carries : ∀ i, 0<i → i≤k →
    (scan v y h (k*(encode v).length) i).tape=
      printed (odd v) y h (k*(encode v).length) (encode v).length

variable {v : List Bool} {k : Nat} {y : Motion} {h : Int}

theorem Bank.sequence
    (a : Bank y h (k*(encode v).length) (encode v)) : Sequence v y h k := by
  let w := encode v
  let m := w.length
  let d := k*m
  have h0 := a.first (odd v)
  have h1 (i : Nat) (l : i+1≤k) := a.next (odd v) ((i+1)*m) (Nat.mul_le_mul_right m l)
  have u : (scan v y h d 0).tape=w.flatMap emit := h0.1
  have t (i : Nat) (l : i+1≤k) :
      (scan v y h d (i+1)).tape=w.flatMap (result (odd v)) := (h1 i l).1
  obtain ⟨f,g,p⟩ := rounds v
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    refine ⟨?_,ordered _ _ _ _ _ i⟩
    cases i
    · exact h0.2.1.trans h0.1.symm
    next i => exact (h1 i l).2.trans (h1 i l).1.symm
  · rw [u];exact f
  · intro i l
    dsimp only
    rw [t i l]
    cases i
    · rw [u];exact g
    next i => rw [t i (by omega)];exact p
  intro i l b
  cases i
  · omega
  next i => exact (t i b).trans h0.2.2.symm

theorem Sequence.readout (a : Sequence v y h k) (i : Nat) (l : i<k) :
    let c := scan v y h (k*(encode v).length)
    let word := (c i).due.map (observe y (c i).site)
    move (state (odd v) word) word.length=state (odd v) (c (i+1)).tape ∧
    (c i).cutoff+371=(c (i+1)).write := by
  dsimp only
  rw [(a.reads i (by omega)).1]
  exact ⟨a.next i l,gap _ _ _ _ _ i⟩

end Rule30.CyclicScan.Echo
