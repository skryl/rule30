import Rule30.QueueDialFlintRelay

/-! The sender is the live moving probe. On either plateau it drives the receiver through ordinary Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

local notation "site" => Penta.Path.site
def single (x : Row) (t : Nat) := run x t (site t-1)
def passed (x : Row) (t : Nat) := heard (single x) t
def edited (x : Row) (t : Nat) := received (Flare.Copy.flip (run x t) (site t)) (site t)

def straight (t : Nat) := ∀u≤91,site (t+u)=site t+↑u

theorem observed (x : Row) (t : Nat) (l : straight t) :
    passed x t ↔ received (run x t) (site t) := by
  have f (j : Nat) (z : j≤91) : single x (t+j)=westRay (run x t) (site t) j := by
    rw [single,run_add,l j z,westRay,frame,show site t+↑j-1=site t-1+↑j by omega]
  have g (u : Nat) (k : u<68) :
      printAt (single x) (t+u)=printAt (westRay (run x t) (site t)) u := by
    simp only [printAt,ink,Nat.add_assoc t]
    rw [f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega),
      f _ (by omega),f _ (by omega)]
  constructor
  · rintro ⟨v,b,c,h⟩
    exact ⟨v-t,by omega,by omega,(g (v-t) (by omega)).symm.trans
      (by rw [Nat.add_sub_of_le b];exact h)⟩
  rintro ⟨u,_,k,h⟩
  exact ⟨t+u,by omega,by omega,(g u k).trans h⟩

variable (p : CTS.Program) (w : Word) (n d : Nat) (e : Bool)
def atTime := mark p w n d+front w n*lapsAt e

theorem ray (l : n<d) (u : Nat) (hu : u≤n+28) :
    site (atTime p w n d e+u)=↑(atTime p w n d e+u:Nat)-↑(pad p w+d:Nat) := by
  have f := window p w n d l e u hu
  rw [block,←Nat.add_assoc] at f
  unfold atTime Penta.Path.site
  rw [Penta.Path.focus _ f]
  unfold mark block;omega

theorem forward (l : n<d) (c : Nat) (fit : c+91≤n+28) :
    straight (atTime p w n d e+c) := by
  intro u hu
  rw [Nat.add_assoc,ray p w n d e l _ (by omega),ray p w n d e l _ (by omega)]
  omega

def activeAt (b : Bool) := decide (d=target w n) && (b==e)

variable (b : Bool) (v : Word) (g : mask w=false) (y : flow p w n=b::v)
  (l : first w n≤d) (r : d≤target w n)

include g y l r in
theorem sender (u : Nat) (hu : u≤n+28) :
    let t := atTime p w n d e+u
    let x := seed p w
    let i := phase (-↑d)
    run x t (site t)=(wheel u i ^^ activeAt w n d e b) ∧
    run x t (site t+1)=wheel u (i+1) := by
  have h := dual p w n d b v g y l r e u hu
  have f := eastern p w n d b v g y l r u hu e
  intro t x i
  have h₁ : run x t (site t+1)=wheel u (i+1) := f 1 (by decide) (by decide)
  have h₂ : neighbor x t=wheel u i := by
    have h₃ := f 12 (by decide) (by decide)
    rw [show stepBy 12=0 from rfl,Fin.add_zero] at h₃
    exact h₃
  refine ⟨?_,h₁⟩
  change (run x t (site t) ^^ neighbor x t)=activeAt w n d e b at h
  rw [h₂] at h
  rw [←h,Bool.xor_comm (run x t _),←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

include g y l r in
theorem launch (c : Nat) (fit : c+91≤n+28) :
    let t := atTime p w n d e+c
    pairAt (run (seed p w) t) (site t) (activeAt w n d e b) (phase (-↑d)) c := by
  have h := Dawn.far w n
  have z := forward p w n d e (by omega) c fit
  intro t u hu
  have f := sender p w n d e b v g y l r (c+u) (by omega)
  dsimp only at f
  rw [←Nat.add_assoc] at f
  unfold frame
  rw [←run_add,show site t+1+↑u=site t+↑u+1 by omega,←z _ hu]
  exact f

include g y l r in
theorem twoWays (c : Nat) (fit : c+91≤n+28) :
    let t := atTime p w n d e+c
    (passed (seed p w) t ↔ d=target w n ∧ b=e) ∧
    (edited (seed p w) t ↔ ¬(d=target w n ∧ b=e)) := by
  have h := Dawn.far w n
  intro t
  rw [observed _ _ (forward p w n d e (by omega) c fit)]
  have z := verdict _ _ _ _ _ (launch p w n d e b v g y l r c fit)
  simpa only [activeAt,←Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    using z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
