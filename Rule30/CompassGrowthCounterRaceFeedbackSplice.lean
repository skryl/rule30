import Rule30.CompassGrowthCounterRaceFeedbackLatch

/-!
Compile fields on opposite sides of zero. The negative field is a
function of the table parameter P and the Y input only. It uses
the isolated periodic histories, never the positive X field.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (lit)
open Quick.Seven.Library.Steer.Back (repair restore)

def cut (p y : Nat) := ray p y+↑(meet p)
def dest (p y : Nat) : Row := fun j =>
  if j≤cut p y then run (feed p y) (meet p) j else Cancel.target j

def field (p y : Nat) := repair (Cancel.lower p) (meet p) (cut p y) (dest p y)
def board (p x y : Nat) : Row := fun j =>
  if j<0 then field p y j else upper (x+1) j

variable (p x y : Nat)

theorem fit :
    run (field p y) (meet p)=dest p y ∧
      ∀ t≤meet p,∀ j>ray p y+↑t,run (field p y) t j=run (Cancel.lower p) t j := by
  have f : ∀ j>cut p y,dest p y j=run (Cancel.lower p) (meet p) j := by
    intro j h
    rw [dest,if_neg (by omega),(Cancel.under p).1]
  have g := restore f
  refine ⟨g.1,fun t l j h => g.2 t l j ?_⟩
  unfold cut
  omega

theorem separate (t : Nat) {j : Int} (q : ray p y+↑t<j) :
    run (board p x y) t j=run (Cancel.seed p x) t j := by
  apply light_cone
  intro i l _
  rw [board,Cancel.seed]
  split
  · have f := (fit p y).2 0 (Nat.zero_le _) i (by omega)
    rw [run,run] at f
    exact f
  rfl

theorem initial {t : Nat} (a : t≤meet p) {j : Int} (l : j<6) :
    run (board p p y) t j=run (field p y) t j := by
  induction t generalizing j with
  | zero =>
    by_cases h : ray p y+↑(0:Nat)<j
    · rw [separate _ _ _ _ h,(fit p y).2 _ a _ h,beneath a a (by omega)]
    rw [run,run,board,if_pos (by unfold ray visit base at h;omega)]
  | succ t ih =>
    by_cases h : ray p y+↑(t+1:Nat)<j
    · rw [separate _ _ _ _ h,(fit p y).2 _ a _ h,beneath a a (by omega)]
    have u : j≤0 := by unfold ray visit base at h;unfold meet base at a;omega
    rw [run,run,step,step,ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem lowerAt {j : Int} (l : j<6) :
    run (field p y) (meet p) j=run (feed p y) (meet p) j := by
  rw [(fit p y).1,dest]
  split
  · rfl
  rename_i h
  rw [behind _ _ (by unfold cut at h;omega),medium,Cancel.target,Growth.replace,if_neg (by omega)]

theorem obscured {t : Nat} (q : t≤meet p+34) :
    lit (run (board p x y) t) ↔ lit (run (Cancel.seed p x) t) := by
  have g : ray p y+↑t< -2 := by unfold ray visit base;unfold meet base at q;omega
  rw [lit,lit,separate _ _ _ _ g,separate _ _ _ _ (by omega),
    separate _ _ _ _ (by omega),separate _ _ _ _ (by omega)]

variable {p x y : Nat}

theorem missHigh (h : p<x) : Queue.Flare.first (board p x y) (meet p+34) := by
  exact ⟨(obscured _ _ _ (by omega)).mpr (xWins h).1,
    fun t l f => (xWins h).2 _ l ((obscured _ _ _ (by omega)).mp f)⟩

theorem missLow (h : x<p) : Queue.Flare.first (board p x y) (meet x+23) := by
  have q : meet x+23≤meet p+34 := by unfold meet base;omega
  exact ⟨(obscured _ _ _ q).mpr (yWins h).1,
    fun t l f => (yWins h).2 _ l ((obscured _ _ _ (by omega)).mp f)⟩

theorem compareRead {i : Nat} (a : i≤p) (b : i≤x) :
    let z := run (board p x y) (meet i)
    z 13=decide (i=x) ∧ step z 7=decide (i=p) ∧
      ∀ v,step (Growth.replace z 6 v) 7=v := by
  have e (j : Int) (l : 6≤j) :
      run (board p x y) (meet i) j=observed p x i j :=
    separate _ _ _ _ (by unfold ray visit meet base;omega)
  dsimp only
  rw [e 13 (by decide),(over a b).2]
  have f := xTest a b
  simp only [step,show (7:Int)-1=6 by decide,show (7:Int)+1=8 by decide,Growth.replace,
    e 6 (by decide),e 7 (by decide),e 8 (by decide),f.1,f.2.1,f.2.2]
  simp [localRule]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
