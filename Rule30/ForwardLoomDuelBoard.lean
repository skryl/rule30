import Rule30.ForwardLoomDuelPulse

/-! The upper arm samples an untouched moving bit at time t.
The lower arm counts t+15+286*k ticks. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open Toggle (atSite)
open Switch.Probe (key sample)

def pin (j : Nat) := Switch.Probe.contact (number j)
def prior (j : Nat) (x : Row) (t : Nat) :=
  repair x t (pin j-1) (key (number j) (run x t))
def due (k t : Nat) := t+(15+arrive k)
def board (j k : Nat) (x : Row) (t : Nat) := join (prior j x t) (due k t)
def reading (j k : Nat) (x : Row) := join (key (number j) x) (15+arrive k)
def site0 (k t : Nat) : Int := 21-143*(↑(due k t)+2)+(39*↑(due k t))%143
def Enough (j t : Nat) := 32*t≤143*j

variable (j k : Nat) (x : Row) (t : Nat)

theorem location : pin j=36+143*↑j := by
  dsimp [pin,Switch.Probe.contact,atSite,number,site]
  omega

theorem high (i : Int) (h : pin j≤i) : key (number j) x i=x i := by
  dsimp only [pin,Switch.Probe.contact] at h
  rw [key,if_neg (by omega),if_neg (by unfold Switch.Probe.contact;omega)]

theorem low (y : Row) (i : Int) (h : i<pin j) :
    key (number j) x i=key (number j) y i := by
  simp only [key,if_pos (show i<Switch.Probe.contact (number j) from h)]

theorem crossing (i : Int) (h : pin j≤i) : reading j k x i=x i := by
  rw [reading,join,if_neg (by rw [location] at h;dsimp [ray];omega),high j x _ h]

theorem commonReading (y : Row) (i : Int) (h : i<pin j) :
    reading j k x i=reading j k y i := by
  rw [reading,reading,join,join,low j x y i h]

theorem restored :
    run (prior j x t) t=key (number j) (run x t) ∧
      ∀ u≤t, ∀ i>pin j-1-↑t+↑u, run (prior j x t) u i=run x u i := by
  apply restore
  intro i hi
  exact high _ _ _ (by omega)

theorem dummy (y : Row) : prior j x (t+1)=repair x (t+1) (pin j-1) (key (number j) y) := by
  have g : ∀ i≤pin j-1, key (number j) (run x (t+1)) i=key (number j) y i :=
    fun i hi => low _ _ _ _ (by omega)
  rw [prior,repair,repair,Rotor.Front.Pair.Compass.Queue.Flare.Key.identical g]

theorem kept (u : Nat) (i : Int) (l : pin j-↑t+↑u≤i) :
    run (board j k x t) u i=run x u i := by
  induction u generalizing i with
  | zero =>
    rw [board,above _ _ _ _ (by
      dsimp [due,ray];rw [location] at l;omega)]
    exact (restored j x t).2 0 (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem western : Base (board j k x t) (site0 k t) 124 := by
  intro i hi
  rw [board,join,if_pos (by unfold ray;unfold site0 at hi;omega),
    below _ _ (by unfold site0 at hi;omega),plain]
  apply same
  unfold site0
  omega

theorem wall : Base (board j k x t) (site0 k t-77) 47 := by
  intro i hi
  rw [western _ _ _ _ _ (by omega)]
  apply same
  omega

theorem safe (e : Enough j t) (s : Nat) (l : s<t) :
    Clear (run (prior j x t) s) (due k t-s) := by
  have p : Base (run (prior j x t) t) (atSite (number j)+6) (124-39*15+6) := by
    rw [(restored ..).1]
    intro i hi
    rw [key,if_pos hi,Switch.plate]
    apply same
    omega
  rw [show t=s+(t-s) by omega,run_add,show s+(t-s)=t by omega] at p
  intro i hi
  rw [Back.past p i (by unfold Enough at e;dsimp [atSite,number,site];omega),plain]
  apply same
  dsimp [due,arrive,number,atSite,site]
  omega

theorem contactRow (e : Enough j t) : run (board j k x t) t=reading j k (run x t) := by
  rw [board,countdown (by unfold due;omega) (safe j k x t e),
    (restored ..).1,show due k t-t=15+arrive k by unfold due;omega];rfl

theorem response : Outcome (reading j k x) (15+finish j k) (Accept j k (!(x (pin j)))) := by
  obtain ⟨s,c⟩ := sample (number j) x
  have h : Toggle.Packet (run (key (number j) x) 15) (number j) (!(x (pin j))) := by
    unfold pin
    cases h : x (Switch.Probe.contact (number j)) <;> rw [h] at s <;> exact s
  apply (compare h k).before
  intro t ht i hi
  rw [c _ ht _ (by dsimp [number,atSite,site];omega),plain]
  apply same
  dsimp [number,atSite,site,arrive]
  omega

theorem signal (e : Enough j t) :
    Outcome (board j k x t) (t+(15+finish j k)) (Accept j k (!(run x t (pin j)))) := by
  have h := response j k (run x t)
  rw [reading,←(restored ..).1] at h
  exact h.before (safe j k x t e)

end Rule30.ForwardLoom.Duel
