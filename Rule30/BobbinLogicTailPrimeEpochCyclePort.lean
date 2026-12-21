import Rule30.BobbinLogicTailPrimeEpochCycleSelect

/-!
Three independent register cells immediately west of a returning
controller. The first high digit is A, a selector is X and an operand
is Y. A transition of A triggers a write to Y on the next tick exactly
when the old A matches X. The new A remains available to later commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)
open Grid.Revisit.Visit.Three (drift)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y : Row} {R : Nat → Nat} {m k i j : Nat}

/-- Keep the controller strictly east of ray m. -/
def Before (x y : Row) (m : Nat) := ∀z : Int, -↑m<z → x z=y z

def load (x : Row) (m : Nat) (s : Tape) : Row := fun z =>
  if -↑m<z then x z else s ((-z).toNat-m)

theorem before (x : Row) (m : Nat) (s : Tape) : Before (load x m s) x m :=
  fun _ l => if_pos l

theorem loaded (x : Row) (m : Nat) (s : Tape) (j : Nat) :
    load x m s (-↑(m+j:Nat))=s j := by
  rw [load,if_neg (by omega)]
  congr 1
  omega

theorem Before.later (h : Before x y m) (i : Nat) :
    Before (frame x i) (frame y i) m := by
  intro z l
  exact Ruler.same (a:= -↑m+1) (fun _ g => h _ (by omega)) i z (by omega)

def a (x : Row) (m t : Nat) := frame x t (-↑m)
def b (x : Row) (m t : Nat) := frame x t (-↑m+1)
def choose (x : Row) (m : Nat) := request (a x m)
def data (x : Row) (m t : Nat) := (a x m t,a x (m+1) t,a x (m+2) t)

def op (g b : Bool) (d : Bool × Bool × Bool) :=
  let (u,v,w) := d
  (u ^^ g,v ^^ (u || b),w ^^ (v || u))

theorem initial (x : Row) (m : Nat) (s : Tape) :
    data (load x m s) m 0=(s 0,s 1,s 2) := by
  have e : load x m s (-↑m)=s 0 := loaded x m s 0
  rw [data,a,a,a,Ruler.origin,e,loaded,loaded]

theorem raw (x : Row) (m t : Nat) :
    a x m t=Rule30.run x t (↑t-↑m) := by
  rw [a,Ruler.frame]
  congr 1
  omega

theorem control (x : Row) (m t : Nat) :
    choose x m t=(b x m t || frame x t (-↑m+2)) := by
  rw [choose,request,a,a,drift,b]
  simp

theorem Before.control (h : Before y x m) (t : Nat) :
    choose y m t=choose x m t ∧ b y m t=b x m t := by
  have e := h.later t
  rw [Port.control,Port.control,b,b,e _ (by omega),e _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem step (x : Row) (m t : Nat) :
    data x m (t+1)=op (choose x m t) (b x m t) (data x m t) := by
  simp only [data,a,op,control,b,drift]
  rw [show -↑(m+1:Nat)+1= -↑m by omega,show -↑(m+1:Nat)+2= -↑m+1 by omega,
    show -↑(m+2:Nat)+1= -↑(m+1:Nat) by omega,show -↑(m+2:Nat)+2= -↑m by omega]

/-- The two command classes never commute. Interchanging them
complements X for every choice of incoming register. -/
theorem reverse (g c d : Bool) (h : c=true → g=true) (v : d=true → g=false)
    (w : Bool × Bool × Bool) :
    (op g c (op (!g) d w)).2.1=(!(op (!g) d (op g c w)).2.1) := by
  have e : ∀ (g c d : Bool) (w : Bool × Bool × Bool),
      (c=true → g=true) → (d=true → g=false) →
      (op g c (op (!g) d w)).2.1=(!(op (!g) d (op g c w)).2.1) := by
    rintro g c d ⟨u,v,w⟩
    decide +revert +kernel
  exact e g c d w h v

theorem nextWrite (x : Row) (m t : Nat) :
    let u := a x m t
    let v := a x (m+1) t
    let w := a x (m+2) t
    a x (m+2) (t+2)=(w ^^ ((u==v) && (u ^^ a x m (t+1)))) := by
  have table : ∀ (g b : Bool) (d : Bool × Bool × Bool),
      (b=true → g=true) →
      (op false false (op g b d)).2.2 =
        (d.2.2 ^^ ((d.1==d.2.1) && (d.1 ^^ (op g b d).1))) := by
    rintro g b ⟨u,v,w⟩
    decide +revert +kernel
  have h : b x m t=true → choose x m t=true := by
    intro v
    rw [control,v,Bool.true_or]
  have q := table _ _ (data x m t) h
  have e := step x m t
  rw [←e] at q
  have y := congrArg (fun z : Bool × Bool × Bool => z.2.2) (step x m (t+1))
  exact y.trans q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
