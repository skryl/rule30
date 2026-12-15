import Rule30.CompassBellApertureSevenSoundBell

/-!
One launch breaks infinitely many synchronized four-cell oscillators.
The station at -533*j receives its last pulse 1677*j ticks later
than the origin. At any one of these pulses a change to its pin
can protect the station and every downstream station forever.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry

def view (s : Row) (j : Nat) : Row := fun i => s (i-533*↑j)

theorem live (s : Row) (j t : Nat) : run (view s j) t=view (run s t) j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    simp only [view,step,show i-1-533*(j:Int)=i-533*↑j-1 by omega,
      show i+1-533*(j:Int)=i-533*↑j+1 by omega]

theorem crossing (n m j : Nat) (b : Bool) :
    view (masked n m b) j=masked (n+j) (m+j) b := by
  funext i
  simp only [view,masked,trial,valve,offset,sender,Canal.board,Canal.lay,Canal.site,
    show i-533*↑j=533*↑n+246+7 ↔ i=533*↑(n+j:Nat)+246+7 by omega,
    show i-533*↑j≤41*↑(13*m:Nat) ↔ i≤41*↑(13*(m+j):Nat) by omega,
    show 41*↑(13*m:Nat)-(i-533*↑j)=41*↑(13*(m+j):Nat)-i by omega,
    show i-533*↑j-41*↑(13*m:Nat)-1=i-41*↑(13*(m+j):Nat)-1 by omega]

theorem wave (n m j : Nat) (b : Bool) (a : 0<m+j) :
    if b=true ∧ m≤n then Report (view (masked n m b) j) (m+j)
    else Ongoing (view (masked n m b) j) := by
  rw [crossing]
  split
  · rename_i h;rw [h.1];exact fires a (by omega)
  rename_i h
  exact missed a (fun g => h ⟨g.1,by omega⟩)

theorem cascade {n m : Nat} (h : m≤n) (j : Nat) (a : 0<m+j) (k : Nat) :
    let s := masked n m true
    let t := 13*pulses (m+j)
    let x := trial (run s t) (4-533*↑j) true
    Rings (view x (j+k)) := by
  have u := (delivery a (show m+j≤n+j by omega)).2.2.2
  rw [←crossing,←count,live] at u
  let s := masked n m true
  let t := 13*pulses (m+j)
  let x := trial (run s t) (4-533*↑j) true
  have e : view x j=trial (view (run s t) j) 4 true := by
    funext i
    simp only [x,view,trial,show i-533*↑j=4-533*↑j ↔ i=4 by omega]
  rw [←e] at u
  have w : view (view x j) k=view x (j+k) := by
    funext i;rw [view,view,view,show i-533*↑k-533*↑j=i-533*↑(j+k:Nat) by omega]
  change Rings (view x (j+k))
  rw [←w]
  apply quiet
  · have q := farther u.1 (13*k)
    intro i
    rw [view,show (0:Int)-↑i-533*↑k=0-41*↑(13*k:Nat)-↑i by omega]
    exact q.phase (by omega) _
  rintro ⟨i,p⟩
  rw [live,Canal.atZero,Canal.hit,view,view] at p
  have g := u.forever (13*k) i
  rw [Canal.hit,show (0:Int)-41*↑(13*k:Nat)=0-533*↑k by omega,
    show (0:Int)-533*↑k+1=0+1-533*↑k by omega] at g
  exact g p

end Rule30.Watched.Control.Seven.Edge.Sound
