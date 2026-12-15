import Rule30.TwoDuplexRegister

/-!
Move one unit out of X. Success enables a second instruction on Y.
The bridge reports the X-zero exit while inverting the raw terminal
borrow into the command for the Y bank. Each bank may have its own
width. The second bank is prepared independently of the first test.
-/
namespace Rule30.Two.Duplex
open Ruler
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (last)

def link : Gate := ⟨true,false,false,true⟩
def second (credit : Bool) (l y : Nat) := link.word :: bank (cells credit l y)
def program (credit : Bool) (k l x y : Nat) := bank (cells false k x) ++ second credit l y
def start (credit : Bool) (j : Int) (k l x y : Nat) :=
  seed j (program credit k l x y) true

def report (x : Row) (j : Int) := frame x 8 (j-12)
def command (x : Row) (j : Int) := frame x 8 (j-16)
def response (credit : Bool) (x : Row) (j : Int) (l : Nat) :=
  output credit (frame x 8) (j-16) l
def rejected (x : Row) (j : Int) (l : Nat) := last (frame x 8) (j-16) l
def before (credit : Bool) (x : Row) (j : Int) (l : Nat) :=
  input credit (frame x 8) (j-16) l

def Answers (credit : Bool) (x : Row) (j : Int) (l y : Nat) (b : Bool) :=
  report x j=b ∧ command x j=(!b) ∧ before credit x j l=y ∧
  rejected x j l=failed credit (!b) y ∧ response credit x j l=write credit (!b) y

variable {credit b : Bool} {r : Row} {j : Int} {k l x y : Nat}

theorem relay (s : space credit l y) (h : Ready r j (second credit l y))
    (u : r (j+1)=true) (a : r j=b) : Answers credit r j l y b := by
  obtain ⟨g,t⟩ := Ready.gate (g:=link) h u
  obtain ⟨e,f,d⟩ := g.run
  rw [a,show link.emit b=b by cases b <;> rfl] at e
  rw [a,show link.next b=(!b) by cases b <;> rfl] at f
  have ready : Ready (frame r 8) (j-16) (bank (cells credit l y) ++ []) := by
    rwa [List.append_nil]
  obtain ⟨i,z,w,_⟩ := splitBank s ready (by rwa [show j-16+1=j-15 by omega]) f
  exact ⟨e,f,i,z,w⟩

theorem front (j : Int) (s : space false k x) (credit : Bool) (l y : Nat) :
    let r := start credit j k l x y
    input false r j k=x ∧ last r j k=decide (x=0) ∧ output false r j k=x-1 ∧
    Ready (atTime r k) (pos j k) (second credit l y) ∧ atTime r k (pos j k+1)=true := by
  obtain ⟨h,u,b⟩ := seed.ready j (program credit k l x y) true
  simpa only [start,failed,write,Bool.not_false,Bool.and_true,Bool.true_and,if_true,
    Bool.false_eq_true,if_false] using splitBank (ws:=second credit l y) s h u b

theorem pair (j : Int) (a : space false k x) (s : space credit l y) :
    let r := start credit j k l x y
    input false r j k=x ∧ last r j k=decide (x=0) ∧ output false r j k=x-1 ∧
    Answers credit (atTime r k) (pos j k) l y (decide (x=0)) := by
  obtain ⟨i,z,w,h,u⟩ := front j a credit l y
  exact ⟨i,z,w,relay s h u z⟩

def change (r : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else r i

/-- Either answer can be forced at the actual handoff, leaving every
other cell intact and retaining the same Y input at its reading times. -/
theorem redirect (j : Int) (a : space false k x) (s : space credit l y) (b : Bool) :
    let r := atTime (start credit j k l x y) k
    let i := pos j k
    (∀ t≠i, change r i b t=r t) ∧ Answers credit (change r i b) i l y b := by
  obtain ⟨_,_,_,h,u⟩ := front j a credit l y
  refine ⟨fun _ ne => if_neg ne,relay s (h.agree _ (fun _ l => if_neg (by omega))) ?_ (if_pos rfl)⟩
  rw [change,if_neg (by omega),u]

theorem timings (r : Row) (j : Int) (k l : Nat) :
    let z := atTime r k
    let i := pos j k
    report z i=run r (8*(k+1)) (j-8*(k+1:Int)+4) ∧
    command z i=run r (8*(k+1)) (j-8*(k+1:Int)) ∧
    rejected z i l=run r (8*(k+1+l)) (j-8*(k+1+l:Int)) := by
  dsimp only [report,command,rejected,last,atTime,pos]
  rw [← add,← add,show 8*k+8=8*(k+1) by omega,show 8*(k+1)+8*l=8*(k+1+l) by omega]
  unfold frame
  exact ⟨congrArg _ (by omega),congrArg _ (by omega),congrArg _ (by omega)⟩

end Rule30.Two.Duplex
