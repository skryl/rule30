import Rule30.CompassGrowthCounterRacePairTagShiftColumnHeld

/-!
There are three ways to enter the shifted orbit. At the chosen
site they differ on at most three samples before time T and
three after. Every window straddling the change is checked.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

inductive Way where
  | marker
  | zero
  | one
deriving DecidableEq

def beforeTurn (w : Way) (d : Nat) :=
  match w with
  | .marker => if d≤3 then decide (d≠1) else Queue.Flare.bit (20-39*(d:Int))
  | .zero => Queue.Flare.bit (20-39*(d:Int))
  | .one => if d=1 then false else Queue.Flare.bit (20-39*(d:Int))

def afterTurn (w : Way) (u : Nat) :=
  if u<3 then if w=.one then decide (u≠2) else decide (u=2)
  else decide (u=9)

def changeWord (w : Way) (p : Nat) :=
  if p<22 then beforeTurn w (22-p) else afterTurn w (p-22)

structure Switches (f : Signal) (T : Nat) (w : Way) : Prop where
  start : T%11=0
  pre : ∀t<T,f t=beforeTurn w (T-t)
  post : ∀u<3,f (T+u)=afterTurn w u
  rest : fixedPart f T

variable {T t : Nat} {w : Way} {f : Signal}

private theorem straddle (w : Way) (i : Fin 13) : regular (changeWord w) (21-i.val) := by
  cases w <;> unfold regular <;> decide +revert +kernel

theorem prior_bit (a : T%11=0) (l : t≤T) :
    cyclic t=Queue.Flare.bit (20-39*↑(T-t:Nat)) := by
  rw [cyclic];apply Queue.Flare.same;omega

theorem Switches.clock (a : Switches f T w) (t : Nat) : regular f t := by
  have p := a.start
  by_cases g : T≤t
  · exact permanent a.rest p g
  by_cases l : t+13<T
  · apply standard
    intro j u
    rw [a.pre _ (by omega),prior_bit p (by omega)]
    cases w <;> simp [beforeTurn,show ¬T-(t+j)≤3 by omega,show T-(t+j)≠1 by omega]
  let d := T-t
  have m : 1≤d ∧ d≤13 := by unfold d;omega
  have b : regular (changeWord w) (22-d) := by
    have e := straddle w ⟨d-1,by omega⟩
    dsimp only at e
    rw [show 21-(d-1)=22-d by omega] at e
    exact e
  apply match_at (u:=22-d) _ (by unfold d;omega) b
  intro j u
  rw [changeWord]
  by_cases c : j<d
  · rw [if_pos (by omega),a.pre _ (by unfold d at *;omega),
      show T-(t+j)=22-(22-d+j) by unfold d;omega]
  rw [if_neg (by omega),show 22-d+j-22=j-d by omega,
    show t+j=T+(j-d) by unfold d at *;omega]
  by_cases e : j-d<3
  · exact a.post _ e
  rw [a.rest _ (by omega),afterTurn,if_neg e,show (j-d)%11=j-d by omega]

theorem Switches.silent (a : Switches f T w) : quiet f := fun t => (a.clock t).2

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
