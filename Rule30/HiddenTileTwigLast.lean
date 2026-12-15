import Rule30.HiddenTileTwigPattern

/-! Put the terminal writer and child on the same spacetime
lattice as all earlier turns. The selector covers the padding
at unit speed. The last turn sends its result directly to Elm. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot Test pair older encode static route)
open Two.Feedback.Five (Held State)
open Fir (view)
open Pine (Below put)
open Recurrent (frame)

def delay (j : Int) : Nat → Row → Row
  | 0,y => y
  | n+1,y => delay j n (put (j-↑n) false y)
def select (p : Test) (s : State) := first (pair (p (Willow.unpack s)) false)
def base := entry.load (delay 0 7192 (view Willow.last 7192))
def endingPlate (p : Test) := static (select p) base
def dock (x : Row) := view (run x 7335) (-7258)
def Final (x : Row) (i : Slot) (p : Test) := Held x (endingPlate p) (encode i)

variable {x y : Row} {i : Slot} {p : Test} {j : Int} {n : Nat}

theorem delay.keep (h : Below x j (delay j n y)) :
    Below (run x n) (j-↑n) y ∧ run x n (j-↑n)=x j := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero,run];exact ⟨h,rfl⟩
  | succ n ih =>
    rw [delay] at h
    obtain ⟨u,b⟩ := ih h
    rw [run,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨u.restore,(u.emit b).trans (Bool.xor_false _)⟩

theorem select.bit (b : Bool) : (start (pair b false)).2.testBit 0=b := by
  cases b <;> decide

theorem firstTurn (x : Row) :
    dock x=view (run (frame (frame x 10) 1) 7192) (-7192) := by
  have h : frame (frame x 10) 1=view (run x 143) (-66) := by
    funext t
    rw [frame,ten,Fir.view_run,←run_add,view,view]
    congr 1;omega
  funext t
  rw [dock,h,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem Final.ready (g : Final x i p) :
    Elm.Loaded (fun _ => Willow.identity) 0 0 (dock x) ∧ dock x 0=p i := by
  have a := route (f:=select p) (y:=base) g
  rw [select,Willow.unpack.encode] at a
  obtain ⟨u,e⟩ := entered (y:=delay 0 7192 (view Willow.last 7192)) a
  have c := e 0 (by cases p i <;> decide)
  rw [select.bit,Int.natCast_zero,Int.add_zero] at c
  have v := delay.keep u
  rw [firstTurn]
  constructor
  · intro j l
    rw [view,v.1 _ (by omega),view,show (7192:Int)+(-7192+j)=j by omega]
    rfl
  rw [view,Int.add_zero,show (-7192:Int)=0-↑(7192:Nat) by decide,v.2,c]

theorem Final.raw (g : Final x i p) :
    Spruce.Window (Oak.window (dock x)) (p i) ∧
    (Cedar.occupied (Oak.window (dock x)) ↔ p i=true) := by
  have a := g.ready.1.inputs (Nat.le_refl _)
  have e (b : Bool) : Willow.identity.use b=b := by cases b <;> rfl
  rw [e,g.ready.2] at a
  exact ⟨a,(Cedar.transcript a 0).2.2.2.2.2⟩

theorem Final.launch (g : Final x i p) :
    Elm.Sent (view (run (dock x) 12965) (-8695)) (p i) := by
  have a := g.ready.1.deliver
  have e (b : Bool) : Willow.identity.use b=b := by cases b <;> rfl
  rwa [e,g.ready.2] at a

theorem sameTime (x : Row) : Oak.window (dock x)=read x := by
  funext i
  rw [Oak.window,Ash.tape,Elm.arrive,dock,Fir.view_run,←run_add,read.actual]
  simp only [view]
  congr 1;omega

end Rule30.HiddenTile.Twig
