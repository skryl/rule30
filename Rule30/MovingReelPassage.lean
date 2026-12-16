import Rule30.MovingReelChain

/-! The 25-site exit leaves room for the entire infinite chain.
The same continuation works for each allowed input to the exit. -/
namespace Rule30.MovingReel
open Packet Plan.Packed HiddenTile
open HiddenTile.Restart (under)
open Routing.Op (LeftEq readied)

def passage (u : Bool) (y : Row) : Row := fun j =>
  if j< -25 then under (pair (key u)) (-10) 15 (fun i => y (i+6)) j else pad u j

def openEnd (u : Bool) (y : Row) := Holly.write (recode u) (Holly.load twin (passage u y))

def Portal (x y : Row) (u a b c : Bool) :=
  Holly.Held x (passage u y) (port u (digits a b c))

def exitRow (x : Row) : Row := fun i => run x 15 (i-6)

variable {x y : Row} {u a b c : Bool} {p : Pairs}

theorem Portal.triple (h : Portal x y u a b c) (l : b=false → c=u) :
    Triple (run x 15) (-6) a b c := by
  let z : Row := fun i => if i< -25 then pad u i else x i
  have g : Holly.Held z (pad u) (port u (digits a b c)) := by
    constructor
    · intro i hi
      rw [show z i=if i< -25 then pad u i else x i by rfl]
      split
      · rfl
      next t => rw [h.base i hi,passage,if_neg t]
    intro i hi
    rw [h.word i hi]
    exact (if_neg (by omega)).symm
  intro i hi
  rw [openPort g l i hi]
  apply light_cone
  intro r hr _
  exact if_neg (by omega)

private theorem shared : ∀ u a b c : Bool,
    let z := port u (digits a b c)
    8≤Holly.width z ∧ same (join 1 25 (key u) (Holly.data z)) (key u) 15=true :=
  by decide +kernel

theorem Portal.west (h : Portal x y u a b c) (i : Int) (l : i< -4) :
    exitRow x i=y i := by
  have r : Has x (-25) 25 (key u) := by
    intro i hi
    rw [h.base _ (by omega),passage,if_neg (by omega),pad]
    congr 1
    omega
  have g := shared u a b c
  have e := deliver (d:=-10) (t:=15) (u:=key u)
    (y:=fun j => y (j+6)) (x:=x) (n:=25+Holly.width (port u (digits a b c)))
    (z:=join 1 25 (key u) (Holly.data (port u (digits a b c))))
    (by rw [show (-10:Int)-↑(15:Nat)= -25 by decide]; exact r.append h.word) (by
      intro j hj
      rw [h.base _ (by omega),passage,if_pos (by omega)]) g.2 (by have := g.1;omega)
  simpa [exitRow] using e (i-6) (by omega)

theorem deck.header (p : Pairs) : Has (deck p 0) (-4) 4 13 := by
  have r := (readied (carry.safe _ _) (deck.load p 0)).1
  intro i l
  rw [←carry.header (p 0).1 (p 0).2 ⟨i,l⟩,r _ (by change 4+i<8;omega)]
  congr 1
  change (-8:Int)+↑(4+i)= -4+↑i
  omega

theorem Portal.live (h : Portal x (deck p 0) u a b c) (l : b=false → c=u) :
    Live (exitRow x) p a b c := by
  obtain ⟨r,q⟩ := Has.split (m:=3) (h.triple l)
  constructor
  · intro i hi
    by_cases g : i< -4
    · exact h.west i g
    have t := (r (i+4).toNat (by omega)).symm.trans (deck.header p (i+4).toNat (by omega))
    rw [show (-4:Int)+↑(i+4).toNat=i by omega,
      show (-6:Int)-4+↑(i+4).toNat=i-6 by omega] at t
    exact t
  intro i hi
  rw [pins,q i hi,exitRow]
  congr 1
  omega

theorem through (h : Holly.Packet x (openEnd u (deck p 0)) (digits a b c))
    (l : b=false → c=u) :
    Live (exitRow (Recurrent.frame x 794)) p a b c := by
  have q := Holly.Packet.run (f:=recode u) (y:=Holly.load twin (passage u (deck p 0))) h
  have r := Holly.Held.step (a:=twin) (y:=passage u (deck p 0))
    (i:=Holly.entry (recode u (digits a b c))) q
  rw [←Recurrent.frame_add,show 792+Holly.cost twin=794 by decide] at r
  exact Portal.live r l

end Rule30.MovingReel
