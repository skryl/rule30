import Rule30.TwoDuplexSigned

/-! Both exits of DECJZ X can be followed by ordinary arithmetic
instructions on Y. The direction table is independent of both banks.
The closing Y terminal doubles as the next guarded command. -/
namespace Rule30.Two.Duplex.Signed
open Ruler
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (last)

abbrev Policy := Bool → Bool

def branch (p : Policy) : Gate := ⟨p false,p true,false,true⟩
def route (p : Policy) (l y : Nat) := (branch p).word :: tape l y
def body (p : Policy) (k l x y : Nat) := bank (cells false k x) ++ route p l y
def board (p : Policy) (j : Int) (k l x y : Nat) := seed j (body p k l x y) true
def stages (k l : Nat) := k+2+l

variable {p : Policy} {r : Row} {j : Int} {k l x y : Nat} {b : Bool}

def Result (r : Row) (i : Int) (l y : Nat) (p : Policy) (b : Bool) :=
  report r i=b ∧ command r i=p b ∧ Done (frame r 8) (i-16) l y (p b)

theorem link (s : room l y) (h : Ready r j (route p l y)) (u : r (j+1)=true)
    (a : r j=b) : Result r j l y p b := by
  obtain ⟨g,t⟩ := Ready.gate (g:=branch p) h u
  obtain ⟨e,f,w⟩ := g.run
  rw [a,show (branch p).emit b=b by cases b <;> rfl] at e
  rw [a,show (branch p).next b=p b by cases b <;> rfl] at f
  exact ⟨e,f,signed s t (by rwa [show j-16+1=j-15 by omega]) f⟩

theorem prepared (p : Policy) (j : Int) (a : space false k x) (l y : Nat) :
    let r := board p j k l x y
    input false r j k=x ∧ last r j k=decide (x=0) ∧ output false r j k=x-1 ∧
    Ready (atTime r k) (pos j k) (route p l y) ∧ atTime r k (pos j k+1)=true := by
  obtain ⟨h,u,b⟩ := seed.ready j (body p k l x y) true
  exact splitBank (ws:=route p l y) a h u b

theorem chain (p : Policy) (j : Int) (a : space false k x) (s : room l y) :
    let r := board p j k l x y
    input false r j k=x ∧ last r j k=decide (x=0) ∧ output false r j k=x-1 ∧
    Result (atTime r k) (pos j k) l y p (decide (x=0)) := by
  obtain ⟨i,f,d,h,u⟩ := prepared p j a l y
  exact ⟨i,f,d,link s h u f⟩

theorem choose (p : Policy) (j : Int) (a : space false k x) (s : room l y) (b : Bool) :
    let r := atTime (board p j k l x y) k
    let i := pos j k
    (∀ t≠i, change r i b t=r t) ∧ Result (change r i b) i l y p b := by
  obtain ⟨_,_,_,h,u⟩ := prepared p j a l y
  refine ⟨fun _ ne => if_neg ne,link s (h.agree _ (fun _ l => if_neg (by omega))) ?_ (if_pos rfl)⟩
  rw [change,if_neg (by omega),u]

theorem terminal {r : Row} {k : Nat} (g : Result (atTime r k) (pos j k) l y p b) :
    last r j (stages k l)=bad y (p b) ∧
    atTime r (stages k l) (pos j (stages k l)+1)=true := by
  obtain ⟨_,_,_,_,_,f,_,d⟩ := g
  unfold rejected last at f
  unfold atTime pos at *
  rw [← add,← add,← add] at f d
  have t : 8*k+(8+(8+8*l))=8*stages k l := by unfold stages;omega
  have i : j-16*k-16-16-16*l=j-16*stages k l := by unfold stages;omega
  rw [t,i] at f d
  exact ⟨f,d⟩

theorem size (p : Policy) (k l x y : Nat) : (body p k l x y).length=stages k l := by
  simp [body,bank,tape,route,length,stages];omega

theorem finite (p : Policy) (j i : Int) (k l x y : Nat) (away : i<j-16*stages k l ∨ j+1<i) :
    board p j k l x y i=false := by
  apply seed.finite
  rwa [size]

end Rule30.Two.Duplex.Signed
