import Rule30.CompassGrowthCounterRaceLoad

/-!
Compose one further X-first comparison with an existing controller
on the very same Rule 30 orbit. The spare time is sufficient for
the physical X probe and every separate refill instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
open Stop (detector)

variable {s u w : Nat} (d : Device s u w) (n : Nat)

def simulation (p : u+fee n<s) : Two.Realizes (table d n) detector where
  Rel := Rel d n
  finish := by
    intro c z h f
    cases h with
    | tail c z h => exact d.simulation.finish h ((ending d n c).mp f)
    | left | right => cases f
    | load a b i y m l h g =>
      rw [Two.stopped,filling,select,dif_pos g,table] at f
      contradiction
  advance := by
    intro c z h f
    cases h with
    | tail c z h =>
      obtain ⟨k,g,v,b⟩ := d.simulation.advance h (fun l => f ((ending d n c).mpr l))
      rw [forward]
      exact ⟨k,g,.tail _ _ v,b⟩
    | load a b i y m l h g =>
      exact ⟨_,fillStep d n l h g⟩
    | left a b i x y l h =>
      obtain ⟨e,g⟩ := chooseX d n (y:=y) (by omega : 0<s) l (by omega : i≤b)
      rw [←g,e]
      cases x with
      | zero =>
        rw [Nat.zero_add] at l
        obtain ⟨q,r⟩ := firstTime n
        refine ⟨spend n 0,q,?_,?_⟩
        · rw [←run_add]
          exact loaded d n l h (Nat.zero_le _)
        intro j hj
        rw [←run_add]
        exact safe (by unfold due;omega)
      | succ x =>
        refine ⟨286*(u+fee n),by unfold fee;omega,?_,?_⟩
        · rw [←run_add,show 286*i+286*(u+fee n)=286*(i+(u+fee n)) by omega]
          exact .right a b _ x y l h
        intro j hj
        rw [←run_add]
        exact safe (by unfold due;omega)
    | right a b i x y l h =>
      obtain ⟨e,g⟩ := chooseY d n (x:=x) (by omega : 0<s) (by omega : i≤a) h
      rw [←g,e]
      cases y with
      | zero =>
        have q : i=b := by simpa using h.symm
        subst i
        refine ⟨26,by decide,?_,?_⟩
        · rw [←run_add]
          exact .tail _ _ (d.terminal x _ (wins (by omega : b≤a)).1)
        intro j hj
        rw [←run_add]
        exact safe (by unfold due;omega)
      | succ y =>
        rw [Nat.mul_succ] at h
        rw [show x+1+(n+w)=x+(n+w)+1 by omega,Nat.mul_succ] at l
        refine ⟨286*(s-(u+fee n)),by omega,?_,?_⟩
        · rw [←run_add,show 286*i+286*(s-(u+fee n))=286*(i+(s-(u+fee n))) by omega]
          exact .left _ _ _ x y (by omega) (by omega)
        intro j hj
        rw [←run_add]
        exact safe (by unfold due;omega)

def compose (p : u+fee n<s) : Device s (u+fee n) (n+w) where
  Q := PC d.Q n
  table := table d n
  labels := inventory d n
  all := listed d n
  startLabel := .testX
  stopLabel := .next d.stopLabel
  simulation := simulation d n p
  beginAt := Rel.left
  terminal := fun x z h => Rel.tail _ _ (d.terminal x z h)
  done := by rw [table,d.done,move]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
