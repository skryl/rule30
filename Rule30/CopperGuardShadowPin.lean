import Rule30.CopperGuardShadowSplice
import Rule30.WatchHeadCanalNeedleReject
import Rule30.CopperChannel
/-!
A counterfactual at the head cell destroys all moving parses
with the original head, yet cannot change the future Chime
verdict. The edit is diagnostic and is excluded from the run.
-/
namespace Rule30.Copper.GuardShadow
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
open GuardPrompt (site ray basis)

variable (p : Program) (w : Word) (r j : Nat)

def pin := GuardPrompt.site p r j (tick p w j)
def original := run (origin p w r) (tick p w j)
def edit := Copper.flip (original p w r j) (pin p w r j)
def changed : Row := fun i => edit p w r j (i+↑(tick p w j)+↑(distance p r))

theorem rightmost :
    Rightmost (changed p w r j) ((current p w).row (elapsed p w j))
      ((current p w).tap (j+1)) := by
  rw [←actual _ _ r,current,Queue.Flare.Focus.location]
  constructor
  · rw [changed,edit,pin,GuardPrompt.site,GuardPrompt.ray,Copper.flip,if_pos rfl,original,physical]
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro i l
  rw [changed,edit,pin,GuardPrompt.site,GuardPrompt.ray,Copper.flip,if_neg (by omega),original,physical]

theorem rejected (h : live p w j) (b : Bool) (v : Word)
    (e : (state p w j).tape=b::v) (i : Nat) (z : Word) :
    ¬parse (current p w) (raw p).length (changed p w r j) i (b::z)=true := by
  have g : (current p w).E=age 0 w := rfl
  have a := (Queue.Binary.reaches g h).2.1
  rw [e] at a
  exact Queue.Binary.noHead a (rightmost p w r j) i z

theorem kept (h : live p w j) :
    Kept p (age 0 w) r (tick p w j) (edit p w r j) := by
  intro i l
  have d := launch p w r j h
  rw [offset] at l
  rw [edit,Copper.flip,if_neg (by unfold pin;omega)]
  rfl

theorem survives (h : live p w j) (v : Nat) :
    (∃t,flag (readRow (run (run (edit p w r j) v) t))=true) ↔ r<age 0 w :=
  (suffix _ _).trans (reports p _ _ (kept p w r j h) v)

theorem inside (h : live p w j) (d : w.length+3≤j) :
    GuardPrompt.Contact (edit p w r j) 0 (scale p*2^j) ↔ r<age 0 w :=
  within p _ _ (kept p w r j h) _ _ (by
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_left _ (GuardPrompt.horizon _ d))

end Rule30.Copper.GuardShadow
