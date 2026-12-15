import Rule30.CompassGrowthCounterRaceDualCode

/-!
The selector computation itself leaves a literal trace at the
doubling boundaries. Each successful Y withdrawal has a real
one-tick complement on that line. The final value enters the
upper socket.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Select (spin)
open Queue.Flare (terminal)

def wire (y i : Nat) := firstSite (commands y)-↑(clock i)

variable {x y i : Nat} {b : Bool}

theorem tailExists (g : i≤y) : ∃ ps, commands y=commands i++ps := by
  induction y with
  | zero =>
    rw [show i=0 by omega];exact ⟨[],(List.append_nil _).symm⟩
  | succ y ih =>
    by_cases e : i=y+1
    · subst i;exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨p,a⟩ := ih (by omega)
    exact ⟨p++flip::passes (clock y-1),by rw [commands,a,List.append_assoc]⟩

theorem wired {ps : List Pins} (e : commands y=commands i++ps) (b : Bool) :
    Ready (run (rail y b) (clock i)) (number y) ps ∧
    point (number y) ps=wire y i ∧
    run (rail y b) (clock i) (wire y i)=spin b i := by
  have f := Ready.split (commands i) (qs:=ps)
    (show Ready (rail y b) (number y) (commands i++ps) by
      rw [←e,←base];exact placed _ _)
  have h : value (rail y b) (number y) (commands i++ps)=b := by
    rw [←e,←base];exact loaded _ _
  have p : point (number y) ps=wire y i := by
    have a := congrArg List.length e
    rw [List.length_append,ticks,ticks] at a
    rw [wire,firstSite,base,point,point,ticks]
    omega
  rw [h,result,ticks] at f
  exact ⟨f.1,p,by rw [←p];exact f.2⟩

theorem transport (a : i≤x) (g : i≤y) (b : Bool) :
    run (board x y b) (clock i) (wire y i)=spin b i := by
  obtain ⟨p,e⟩ := tailExists g
  have h := order a
  rw [ahead _ _ _ _ (by rw [wire,pointAt];unfold right change;omega)]
  exact (wired e b).2.2

theorem toggled (a : i≤x) (g : i<y) (b : Bool) :
    let j := wire y i
    let z := run (board x y b) (clock i)
    z (j-2)=true ∧ z (j-1)=false ∧ z j=spin b i ∧ step z (j-1)=spin b (i+1) := by
  let j := wire y i
  let z := run (board x y b) (clock i)
  obtain ⟨ps,e⟩ := tailExists (i:=i+1) g
  rw [commands,List.append_assoc,List.cons_append] at e
  obtain ⟨q,d,_⟩ := wired e b
  obtain ⟨l,r⟩ := q.pins
  rw [shift] at d
  rw [show point (number y) (passes (clock i-1)++ps)=j-1 by unfold j;omega,
    show j-1-1=j-2 by omega] at l
  rw [show point (number y) (passes (clock i-1)++ps)=j-1 by unfold j;omega] at r
  have p (v : Int) (u : j-2≤v) : z v=run (rail y b) (clock i) v := by
    have t := order a
    apply ahead
    unfold j wire at u
    rw [pointAt] at u
    unfold right change
    omega
  have e : z (j-2)=true := (p _ (Int.le_refl _)).trans l
  have f : z (j-1)=false := (p _ (by omega)).trans r
  have m : z j=spin b i := transport a (Nat.le_of_lt g) b
  refine ⟨e,f,m,?_⟩
  change step z (j-1)=_
  rw [step,show j-1-1=j-2 by omega,Int.sub_add_cancel,e,f,m,spin]
  simp [localRule]

theorem inputY (a : y≤x) (b : Bool) :
    run (board x y b) (clock y) (terminal (number y))=spin b y := by
  have h : wire y y=terminal (number y) := by
    rw [wire,firstSite,base,point,ticks,Int.add_sub_cancel]
  rw [←h]
  exact transport a (Nat.le_refl _) b

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
