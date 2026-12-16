import Rule30.CopperGuardPierFlight

/-!
At launch, a one-cell diagnostic edit removes every moving parse
with the old head. At the receiver, it leaves every earlier reading
identical and suppresses the first alarm. Later alarms are allowed.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

variable (p : Program) (w : Word) (i : Int) (j : Nat)

def sourceRow := run (load p (age 0 w) i) (tick p w j)
def edit := Copper.flip (sourceRow p w i j) (pin p w i j)
def altered : Row := fun k => edit p w i j (place p w i (tick p w j) k)

theorem face (h : live p w (j+1)) :
    sourceRow p w i j (pin p w i j)=basis p j ↔
      (state p w j).tape.head?=some true := by
  change imageAt p w i j (GuardPrompt.ray p j)=_ ↔ _
  rw [observed,physical]
  exact GuardPrompt.bit 0 h

theorem contrast :
    Rightmost (altered p w i j) ((current p w).row (elapsed p w j))
      ((current p w).tap (j+1)) := by
  rw [←actual _ _ 0,←observed _ _ i,current,Queue.Flare.Focus.location]
  constructor
  · rw [altered,edit,pin,GuardPrompt.ray,Copper.flip,if_pos rfl]
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro m l
  rw [altered,edit,pin,GuardPrompt.ray,Copper.flip,if_neg (by unfold place;omega)]
  rfl

theorem rejected (h : live p w j) (b : Bool) (v : Word)
    (e : (state p w j).tape=b::v) (k : Nat) (z : Word) :
    ¬parse (current p w) (raw p).length (altered p w i j) k (b::z)=true := by
  have g : (current p w).E=age 0 w := rfl
  have a := (Queue.Binary.reaches g h).2.1
  rw [e] at a
  exact Queue.Binary.noHead a (contrast p w i j) k z

theorem delayed (x : Row) (s t : Nat) (a : span p≤t) :
    Alarm p (run x s) t ↔ Alarm p x (s+t) := by
  have m : 11≤t := by unfold span at a;omega
  simp only [Alarm,←run_add,a,true_and,show span p≤s+t by omega,
    show s+t-span p=s+(t-span p) by omega,show s+t-11=s+(t-11) by omega,Nat.add_assoc]

theorem direction : Rightmost (edit p w i j) (sourceRow p w i j) (pin p w i j) := by
  constructor
  · rw [edit,Copper.flip,if_pos rfl]
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro k e
  rw [edit,Copper.flip,if_neg (by omega)]

variable {p w i j} {d : Nat}

theorem Flight.before (g : Flight p w i j d) (t : Nat) (l : t<d) :
    run (edit p w i j) t 0=run (sourceRow p w i j) t 0 := by
  have h := direction p w i j
  have z := (Ruler.front h t).2 (-↑t) (by have := g.cross;omega)
  simpa only [frame,show -↑t+(↑t:Int)=0 by omega] using z

theorem Flight.reversed (g : Flight p w i j d) :
    run (edit p w i j) d 0≠run (sourceRow p w i j) d 0 := by
  have h := direction p w i j
  simpa only [frame,g.cross] using (Ruler.front h d).1

theorem Flight.veto (g : Flight p w i j d) (t : Nat) (l : t≤d) :
    ¬Alarm p (edit p w i j) t := by
  rintro ⟨a,⟨k,m,u⟩,b⟩
  have r : 11≤t := by unfold span at a;omega
  rw [g.before (t-11) (by omega)] at b
  rcases Nat.lt_or_eq_of_le l with e|rfl
  · rw [g.before _ e] at b
    rw [g.before _ (by unfold span at *;omega)] at u
    exact g.first.2 _ (Nat.add_lt_add_left e _) ((delayed _ _ _ _ a).mp ⟨a,⟨k,m,u⟩,b⟩)
  have q : Alarm p (sourceRow p w i j) t := (delayed _ _ _ _ a).mpr g.first.1
  exact (show ∀u v w : Bool,u≠v → v≠w → u≠w → False by decide) _ _ _ g.reversed q.2.2 b

end Rule30.Copper.GuardPier
