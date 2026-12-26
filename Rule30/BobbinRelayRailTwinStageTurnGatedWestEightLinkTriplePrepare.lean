import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleRun
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryBack

/-!
Add a complete instruction list beyond the literal packet. At the
meeting the contact is the newly computed three-input result.
This uses additional initial cells strictly west of all six literals.
Those cells can depend on the launch and the requested continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 12000

def rewind (x : Row) (a : Int) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, p => p
  | t+1, p => rewind x a t (Entry.prior (Rule30.run x t (a+↑t))
      (Rule30.run x t (a+↑t+1)) p)

def extend (x : Row) (a : Int) (t : Nat) (p : Nat → Bool) : Row := fun i =>
  if i<a then rewind x a t p (a-1-i).toNat else x i

theorem rewindSpec (x : Row) (a : Int) (t : Nat) (p : Nat → Bool) :
    Edge (Rule30.run (extend x a t p) t) (a+↑t) p := by
  induction t generalizing p with
  | zero =>
    intro j
    rw [Rule30.run,show a+↑(0:Nat)=a by omega,extend,if_pos (by omega),
      show (a-1-(a-1-↑j)).toNat=j by omega,rewind]
  | succ t ih =>
    let q := Entry.prior (Rule30.run x t (a+↑t)) (Rule30.run x t (a+↑t+1)) p
    have h (i : Int) (l : a≤i) : extend x a t q i=x i := if_neg (by omega)
    have y := Entry.nextEdge (ih q)
      (eastCone h _ _ (by omega)) (eastCone h _ _ (by omega))
    rw [Rule30.run,show a+↑(t+1:Nat)=a+↑t+1 by omega]
    exact y

def date (d : Nat) := 8*(distance d+3)+1
def site (d : Nat) := -↑(distance d)-(4:Int)
def cut (d : Nat) := -9*↑(distance d)-(29:Int)
def initial (d : Nat) (u v e : Bool) (w : Nat) (cs : List Op) :=
  extend (board d u v e w) (cut d) (date d) (profile cs)

variable (d : Nat) (u v e : Bool) (w : Nat) (cs : List Op)

theorem diagonal : cut d+↑(date d)=site d := by unfold site cut date;omega

theorem original (i : Int) (h : cut d≤i) :
    initial d u v e w cs i=board d u v e w i := if_neg (by omega)

theorem retained (t : Nat) (i : Int) (h : cut d+↑t≤i) :
    Rule30.run (initial d u v e w cs) t i=Rule30.run (board d u v e w) t i :=
  eastCone (original d u v e w cs) t i h

theorem installed :
    Ready (Rule30.run (initial d u v e w cs) (date d)) (site d) cs := by
  rw [←diagonal]
  exact rewindSpec _ _ _ _

theorem patch :
    Same (initial d u v e w cs) (band (-9))
      (site d-6-545*↑cs.length-68*↑(date d)) ∧
    ∀i : Nat,w≤i → initial d u v e w cs (↑i)=false := by
  have a : Rule30.run (band (-9)) (date d)=band (site d) := by
    rw [atBand]
    funext i
    rw [band,band]
    apply seaEq
    unfold site date
    omega
  have b := bounded cs (installed d u v e w cs)
  rw [←a] at b
  refine ⟨reverseTail _ b,?_⟩
  intro i l
  rw [original _ _ _ _ _ _ _ (by unfold cut;omega),
    show (↑i:Int)=0+↑i by omega,(ends d u v e w).1]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt l Nat.lt_two_pow_self)

theorem live :
    let x := initial d u v e w cs
    let t := date d-1
    let p := site d
    Rule30.run x t (p-1)=true ∧ Rule30.run x t p=(!e) ∧
    Rule30.run x t (p+1)=(!(u && v)) ∧ Rule30.run x (date d) p=(u && v && e) := by
  have h := (firing d u v e w).2.2.2
  dsimp only
  rw [retained _ _ _ _ _ _ _ _ (by unfold site cut date;omega),
    retained _ _ _ _ _ _ _ _ (by unfold site cut date;omega),
    retained _ _ _ _ _ _ _ _ (by unfold site cut date;omega),
    retained _ _ _ _ _ _ _ _ (by unfold site cut date;omega),
    show date d-1=8*(distance d+3) by unfold date;omega,
    show site d= -↑(distance d)-(3:Int)-1 by unfold site;omega,
    show -↑(distance d)-(3:Int)-1-1= -↑(distance d)-(3:Int)-2 by omega,
    show -↑(distance d)-(3:Int)-1+1= -↑(distance d)-(3:Int) by omega]
  exact ⟨h.2.2.1,h.2.1,h.1,h.2.2.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
