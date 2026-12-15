import Rule30.CompassGrowthCounterRaceRelayResult

/-!
A single Y wave supports two read velocities. The first
X paired visits sample one unit every 858 ticks while
stationary. After X empties, moving east at full speed
samples each remaining Y unit in 286 ticks. No new Y
probe is installed at the handoff.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Queue.Flare (bit)
open Center.Reverse (word short)

def turn (x : Nat) := 858*x
def launch (x : Nat) := turn x+1
def visit (x i : Nat) := turn x+286*i
def site (p : Int) (i : Nat) := p+286*↑i
def shift (p : Int) (z : Row) : Row := fun j => z (j-p+13)
def ref (p : Int) := shift p (run ether 288)
def sky (p : Int) (y : Nat) := shift p (run (upper (3*y+1)) 288)

theorem translated (p : Int) (z : Row) (t : Nat) (j : Int) :
    run (shift p z) t j=run z t (j-p+13) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show j-1-p+13=j-p+13-1 by omega,
      show j+1-p+13=j-p+13+1 by omega]

theorem high (p : Int) (y t : Nat) (j : Int) :
    run (sky p y) t j=run (upper (3*y+1)) (288+t) (j-p+13) := by
  rw [sky,translated,←run_add]

theorem normal (p : Int) (t : Nat) (j : Int) :
    run (ref p) t j=bit (90+39*↑t+(j-p+13)) := by
  rw [ref,translated,←run_add,periodic]
  exact Queue.Flare.same (by omega)

variable {p j : Int} {t i x y : Nat}

theorem undisturbed (h : j-p+13<head (3*y+1)-↑((288+t)/2:Nat)) :
    run (sky p y) t j=run (ref p) t j := by
  rw [high,before _ _ h,ref,translated,←run_add]

theorem wave (h : x+i≤y) :
    let w := run (sky p y) (visit x i)
    w (site p i-1)=false ∧ w (site p i)=false ∧ w (site p i+1)=decide (x+i=y) := by
  dsimp only
  by_cases e : x+i=y
  · subst y
    have a := ((incoming (3*(x+i)+1)).run (288+visit x i)).2
    unfold Queue.Flare.center Queue.Flare.site at a
    rw [show (18+(288+visit x i))%26=20 by unfold visit turn;omega,
      show (9:Int)+13*↑(11*(3*(x+i)+1)+1:Nat)-↑((18+(288+visit x i))/2:Nat)=
        site p i-1-p+13 by unfold site visit turn;omega] at a
    have f : ∀ k : Fin 32, (Queue.Flare.flight 20).testBit k.val=true →
      k.val.testBit 0=false ∧ k.val.testBit 1=false ∧ k.val.testBit 2=true := by decide +kernel
    have g := f ⟨word _ _ 5,short ..⟩ a
    dsimp only at g
    rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
      Center.word_bit _ _ (by decide),show site p i-1-p+13+↑(0:Nat)=site p i-1-p+13 by omega,
      show site p i-1-p+13+↑(1:Nat)=site p i-p+13 by omega,
      show site p i-1-p+13+↑(2:Nat)=site p i+1-p+13 by omega] at g
    rw [high,high,high,decide_eq_true rfl]
    exact g
  have f (d : Int) (l : d≤1) :
      run (sky p y) (visit x i) (site p i+d)=bit (103+d) := by
    rw [undisturbed (by unfold head site visit turn;omega),normal]
    exact Queue.Flare.same (by unfold site visit turn;omega)
  rw [show site p i-1=site p i+(-1) by omega,f _ (by decide),
    show run (sky p y) (visit x i) (site p i)=_ by simpa using f 0 (by decide),
    f _ (by decide),decide_eq_false e]
  decide

theorem reads (h : x+i≤y) :
    run (sky p y) (visit x i+1) (site p i)=decide (x+i=y) := by
  obtain ⟨a,b,c⟩ := wave (p:=p) h
  rw [run,step,a,b,c]
  simp [localRule]

theorem writes (h : x+i<y) :
    run (sky p y) (visit x i+1+1) (site p i+1)=true := by
  have f : run (sky p y) (visit x i+1) (site p i+1)=true := by
    rw [undisturbed (by unfold site visit turn head;omega),normal,
      Queue.Flare.same (j:=143) (by unfold site visit turn;omega)]
    decide
  rw [run,step,Int.add_sub_cancel,reads (by omega : x+i≤y),decide_eq_false (by omega),f]
  simp [localRule]

theorem west (a : x≤y) (l : t≤turn x) (u : j<p) :
    run (sky p y) t j=run (ref p) t j := by
  by_cases b : t=turn x ∧ j=p-1
  · obtain ⟨rfl,rfl⟩ := b
    have g := (wave (p:=p) (i:=0) (x:=x) (y:=y) (by omega)).1
    simp [visit,site] at g
    rw [g,normal,Queue.Flare.same (j:=102) (by unfold turn;omega)]
    decide
  exact undisturbed (by unfold turn at *;unfold head;omega)

theorem atTurn (a : x≤y) : run (sky p y) (turn x) p=run (ref p) (turn x) p := by
  have g := (wave (p:=p) (i:=0) (x:=x) (y:=y) (by omega)).2.1
  simp [visit,site] at g
  rw [g,normal,Queue.Flare.same (j:=103) (by unfold turn;omega)]
  decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
