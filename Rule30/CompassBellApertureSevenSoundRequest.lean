import Rule30.CompassBellApertureSevenSoundReception

/-! At every earlier 1110 pulse, site 4 was high. The incoming
packet pulls it low on one pulse. Restoring it then preserves all
downstream oscillators, even though the mark was already read. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def pulse (t m : Nat) := 13*(10*t+73+129*m)
def approach (t m : Nat) := t+(57+129*(t+6+13*m))

structure Strike (x : Row) (t m : Nat) : Prop where
  first : Break x (pulse t m+12)
  earlier : ∀ i<pulse t m,Ticks (run x i) → run x i 4=true
  ready : Request (run x (pulse t m))
  reset : Canal.Locked (trial (run x (pulse t m)) 4 true) 0 0

variable {x : Row} {t m : Nat} {a : Bool}

theorem times (t m : Nat) :
    pulse t m=approach t m+118 ∧ pulse t m+12=date t m ∧ pulse t m%13=0 := by
  unfold pulse approach date
  omega

private theorem west (h : At x t m a) (i : Nat) (u : i≤t) :
    Lower (run x i) 41 (12+i) := by
  have q := shield h.1.1
  rw [show t=i+(t-i) by omega,run_add] at q
  have z := farther (Canal.Latch.west q) (i+4+13*m)
  rw [show Landing.base (i+(t-i)) m-41*↑(t-i:Nat)-41*↑(i+4+13*m:Nat)=41 by
    unfold Landing.base Canal.Latch.origin Canal.Latch.distance Canal.site;omega] at z
  exact z.phase (by omega)

private theorem high (h : At x t m a) (i : Nat) (u : i%13=0)
    (f : ∀ j,j+t<i → ¬Canal.hit (run (run x t) j) 41) : run x i 4=true := by
  have k : Lower (run x i) 41 (12+i) := by
    clear u
    induction i with
    | zero => exact west h 0 (by omega)
    | succ i ih =>
      by_cases l : i<t
      · exact west h _ l
      have q := ih (fun j g => f j (by omega))
      have e := f (i-t) (by omega)
      rw [←run_add,show t+(i-t)=i by omega] at e
      exact q.next e
  rw [show (4:Int)=41-↑(37:Nat) by omega,k.phase (u:=12) (by omega)]
  decide +kernel

theorem ongoing (h : At x t m false) : Ongoing x := by
  have e := silent h
  refine ⟨e,fun i z => high h _ ((e.cadence _).mp z) ?_⟩
  intro j _
  have r := off h (t+6+13*m) j
  rwa [show base t m-41*↑(t+6+13*m:Nat)=41 by unfold base distance Canal.site;omega] at r

theorem strike (h : At x t m true) : Strike x t m := by
  obtain ⟨z,v⟩ := reaches h (t+6+13*m)
  rw [show base t m-41*↑(t+6+13*m:Nat)=41 by unfold base distance Canal.site;omega] at z v
  rw [←run_add,←approach] at v
  obtain ⟨q,_,f,e⟩ := lastPulse (b:=0) v
  rw [←run_add,←(times t m).1] at f e
  have g := broken h
  rw [←(times t m).2.1] at g
  have a := (times t m).2.2
  refine ⟨g,?_,⟨(g.cadence _ (by omega)).mpr a,f⟩,e⟩
  intro i l u
  have p := (g.cadence i (by omega)).mp u
  have d := (times t m).1
  by_cases w : i<approach t m
  · exact high h i p (fun j y => z.2 j (by unfold approach at w;omega))
  rw [show i=approach t m+(i-approach t m) by omega,run_add]
  exact q _ (by omega) (by omega)

theorem cascade (h : At x t m true) (j k : Nat) :
    let y := trial (run x (pulse t (m+j))) (4-533*↑j) true
    Rings (view y (j+k)) := by
  have u := (strike (across h j)).reset
  rw [live] at u
  let y := trial (run x (pulse t (m+j))) (4-533*↑j) true
  have e : view y j=trial (view (run x (pulse t (m+j))) j) 4 true := by
    funext i
    simp only [y,view,trial,show i-533*↑j=4-533*↑j ↔ i=4 by omega]
  rw [←e] at u
  have w : view (view y j) k=view y (j+k) := by
    funext i;rw [view,view,view,show i-533*↑k-533*↑j=i-533*↑(j+k:Nat) by omega]
  change Rings (view y (j+k))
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

end Rule30.Watched.Control.Seven.Edge.Sound.Shell
