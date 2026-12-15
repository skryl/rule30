import Rule30.CompassGrowthCounterRaceSelectPins

/-!
The current control bit is on the line at every Y read.
A successful withdrawal actually toggles it in the next tick.
On the final Y test the bit is exactly the socket terminal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (terminal)

def wire (y i : Nat) := firstSite (commands y)-↑(clock i)
def rowY (x y : Nat) (b : Bool) (i : Nat) := run (board x y b) (clock i)
def rowX (x y : Nat) (b : Bool) (i : Nat) := run (board x y b) (clock i+1)

variable {x y i : Nat} {b : Bool}

theorem wired (g : i≤y) (b : Bool) :
    Ready (run (rail y b) (clock i)) (number y) (segments (y-i)) ∧
      run (rail y b) (clock i) (wire y i)=spin b i := by
  have e : commands i++segments (y-i)=commands y := by
    rw [commands,commands,List.append_assoc,←add,Nat.add_sub_of_le g]
  have f := Ready.split (commands i) (qs:=segments (y-i))
    (show Ready (rail y b) (number y) (commands i++segments (y-i)) by
      rw [e,←base];exact placed _ _)
  have h : value (rail y b) (number y) (commands i++segments (y-i))=b := by
    rw [e,←base];exact loaded _ _
  have p : point (number y) (segments (y-i))=wire y i := by
    rw [wire,firstSite,base,point,point,size,ticks]
    unfold clock
    omega
  rw [h,result,ticks] at f
  exact ⟨f.1,by rw [←p];exact f.2⟩

theorem carry (a : i≤x) (g : i≤y) (b : Bool) : rowY x y b i (wire y i)=spin b i := by
  rw [rowY,ahead _ _ _ _ (by rw [wire,pointAt];unfold right change scale clock;omega)]
  exact (wired g b).2

theorem toggled (a : i≤x) (g : i<y) (b : Bool) :
    let j := wire y i
    let z := rowY x y b i
    z (j-2)=true ∧ z (j-1)=false ∧ z j=spin b i ∧ step z (j-1)=spin b (i+1) := by
  let j := wire y i
  let z := rowY x y b i
  have q := (wired (Nat.le_of_lt g) b).1
  have k : y-i=1+(y-i-1) := by omega
  rw [k,add,show segments 1=flip::passes 25 by rfl,List.cons_append] at q
  have d : point (number y) (passes 25++segments (y-i-1))=j-1 := by
    unfold j
    rw [wire,firstSite,base,point,point,List.length_append,size,ticks]
    have f : (passes 25).length=25 := rfl
    rw [f];unfold clock;omega
  obtain ⟨l,r⟩ := q.pins
  rw [d,show j-1-1=j-2 by omega] at l
  rw [d] at r
  have p (v : Int) (u : j-2≤v) : z v=run (rail y b) (clock i) v := by
    apply ahead
    unfold j wire at u
    rw [pointAt] at u
    unfold right scale change clock
    unfold clock at u
    omega
  have e : z (j-2)=true := (p _ (Int.le_refl _)).trans l
  have f : z (j-1)=false := (p _ (by omega)).trans r
  have m : z j=spin b i := carry a (Nat.le_of_lt g) b
  refine ⟨e,f,m,?_⟩
  change step z (j-1)=_
  rw [step,show j-1-1=j-2 by omega,Int.sub_add_cancel,e,f,m,spin]
  simp [localRule]

theorem socketAt (y : Nat) : wire y y=terminal (number y) := by
  rw [wire,firstSite,base,point,ticks,Int.add_sub_cancel]

theorem arrived (l : y≤x) (b : Bool) :
    rowY x y b y (terminal (number y))=spin b y := by
  rw [←socketAt]
  exact carry l (Nat.le_refl _) b

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
