import Rule30.DoubleRelayChoice
import Rule30.DoubleRecall
import Rule30.Front

/-!
One extra cell, beyond the ordinary packet, makes the moving launch
positions readable from a current finite row. It measures the tape
length independently of the initial choice and the later choices.
-/
namespace Rule30.Two.Choice.Index
open Feedback.Wall
open Feedback (input)
open Recurrent Recurrent.Line
open Double (Edge)

def tag (m : Nat) : Int := 18*m+138
def put (r : Row) (m : Nat) : Row := fun i =>
  if i=12*m+138 then true else r i

def seed (x y : Nat) (g : Bool) := put (raw x y g) (extent x y)
def tape (x y : Nat) (g : Bool) := board (seed x y g) (max x y) (padding x y)
def row (w : List Bool) := let (x,y,g) := Feedback.args w; tape x y g

def encoding := Feedback.patch Feedback.Parity.period (fun w => -66*↑(width w))
  (fun w => 84*width w+139) row

theorem marker (x y : Nat) (g : Bool) (i : Int) :
    tape x y g i=(if i=tag (extent x y) then true else install x y g i) := by
  simp only [tape,board,seed,put,install,place,tag,extent]
  split <;> split <;> first | rfl | omega

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  have l (i : Int) : row w i=(if i=tag (width w) then true else Choice.row w i) :=
    marker _ _ _ _
  apply Feedback.patched
  · intro i hi
    rw [l,if_neg (by unfold tag;omega),← Choice.encoding_row,Encoding.row,if_pos (show i<Choice.encoding.start w from hi)]
    rfl
  intro i hi
  rw [l,if_neg (by unfold tag;omega)]
  change Feedback.seed _ _ (i-6*↑(width w))=false
  rw [Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=tape x y g := by
  rw [encoding_row,row,Feedback.args_input]

theorem initialized (x y : Nat) (g : Bool) :
    Ready (seed x y g) (max x y) x y g (padding x y) := by
  have a := compiled x y g
  refine ⟨rfl,⟨?_,?_⟩,a.space,a.phase⟩
  · intro i hi
    rw [seed,put,if_neg (by omega),a.legal.base _ hi]
  intro i hi
  rw [seed,put,if_neg (by omega),a.legal.data _ hi]

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) (entry x y g) ↔
      detector.eventually (encoding.row (input x y g)) := by
  rw [launch]
  exact simulation.correct (View.start (initialized x y g))

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x y g)) t) ↔
      t=13*extent x y+4 ∧ accepts x y g := by
  rw [launch];exact (initialized x y g).alarm _

private theorem front {z : Row} {r : Int} (h : Edge z r) (t : Nat) :
    Edge (run z t) (r+t) := by
  have f : Rightmost z (fun _ => false) r := ⟨by rw [h.1];exact Bool.noConfusion,h.2⟩
  have q := f.after t
  have p : run (fun _ => false) t=(fun _ => false) := by
    clear q
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rw [p] at q
  exact ⟨(by have u : run z t (r+t)≠false := q.1; simpa using u),q.2⟩

def lastBit (g : Bool) : Int := if g then 99 else 101

private theorem ordinary (x y : Nat) (g : Bool) :
    Edge (install x y g) (6*↑(extent x y)+lastBit g) := by
  have a := (compiled x y g).legal.data
  have h (i : Int) (p : 0≤i) (u : i<102) :
      install x y g (6*↑(extent x y)+i)=(word (signal g)).testBit i.toNat := by
    have e := a i.toNat (by omega)
    change raw x y g (6*↑(extent x y)+i-6*↑(extent x y))=_
    rw [e,show (6: Int)*↑(extent x y)+i-6*↑(extent x y)=0+↑i.toNat by omega]
  constructor
  · rw [h _ (by unfold lastBit;split <;> omega) (by unfold lastBit;split <;> omega)]
    cases g <;> decide
  intro j hj
  let i := j-6*↑(extent x y)
  by_cases p : i<102
  · have q : i=100 ∨ i=101 := by unfold i;unfold lastBit at hj;split at hj <;> omega
    have u : g=true := by cases g <;> unfold lastBit at hj <;> simp at * <;> omega
    rw [show j=6*↑(extent x y)+i by unfold i;omega,h _ (by omega) p,u]
    rcases q with e|e <;> rw [e] <;> decide
  change Feedback.seed _ _ i=false
  rw [Feedback.seed,if_neg (by omega),if_neg p]

theorem edge (x y : Nat) (g : Bool) (t : Nat) :
    Edge (run (tape x y g) t) (tag (extent x y)+t) := by
  apply front
  constructor
  · rw [marker,if_pos rfl]
  intro j hj
  rw [marker,if_neg (by omega)]
  apply (ordinary x y g).2
  unfold tag at hj;unfold lastBit;split <;> omega

/-- The upper bound may be any right bound on the support. -/
def last (z : Row) : Nat → Nat
  | 0 => 0
  | n+1 => if z (n+1 : Nat) then n+1 else last z n

theorem last_eq {z : Row} {i b : Nat} (h : z i=true) (a : i≤b)
    (u : ∀ j : Nat, i<j → j≤b → z j=false) : last z b=i := by
  induction b with
  | zero => rw [last];omega
  | succ b ih =>
    rw [last]
    by_cases p : i=b+1
    · rw [← p,if_pos h]
    rw [u _ (by omega) (by omega),if_neg (by decide)]
    exact ih (by omega) (fun j l r => u _ l (by omega))

def read (z : Row) (b : Nat) : Nat × Nat :=
  let e := last z b
  let h := last z (e/2)
  let m := (e-h-37)/12
  (m,e-(18*m+138))

theorem room (x y : Nat) : 1040*max x y+8+64≤6*extent x y := by
  unfold extent distance padding Feedback.Pad.chooseDelay Feedback.Pad.compact Feedback.Pad.delay
  rw [size];split <;> omega

theorem recover (x y : Nat) (g : Bool) {t b : Nat}
    (ht : t≤1040*max x y+8) (hb : tag (extent x y)+t≤b) :
    read (run (tape x y g) t) b=(extent x y,t) := by
  let m := extent x y
  let z := run (tape x y g) t
  let e := 18*m+138+t
  let h := (6*↑m+lastBit g+t).toNat
  have k : t+64≤6*m := by have := room x y;unfold m;omega
  have eq : (e : Int)=tag m+t := by unfold e tag;omega
  have l : (h : Int)=6*↑m+lastBit g+t := by unfold h lastBit;split <;> omega
  have r : h≤e/2 := by unfold e;unfold lastBit at l;split at l <;> omega
  have v : last z b=e := by
    have p : Edge z e := by rw [eq];exact edge x y g t
    exact last_eq p.1 (by unfold m at eq;omega) (fun _ a _ => p.2 _ (by omega))
  have clear (i : Nat) (p : i≤e/2) : z i=run (install x y g) t i := by
    apply light_cone
    intro j _ hj
    rw [marker,if_neg]
    change j≠tag m
    unfold e at p
    unfold tag;omega
  have w : last z (e/2)=h := by
    have q : Edge (run (install x y g) t) h := by rw [l];exact front (ordinary x y g) t
    refine last_eq ((clear h r).trans q.1) r ?_
    intro j p u
    rw [clear _ u,q.2 _ (by omega)]
  change read z b=(m,t)
  simp only [read,v,w]
  have p : (e-h-37)/12=m := by unfold e;unfold lastBit at l;split at l <;> omega
  rw [p]
  rw [show e-(18*m+138)=t by unfold e;omega]

end Rule30.Two.Choice.Index
