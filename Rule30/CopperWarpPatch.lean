import Rule30.CopperWarpClock

/-! A finite patch with fixed exteriors. Testing a single edited site against a future command uses the rightmost-displacement argument of Queue.Dial.Seal. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
set_option maxRecDepth 4096
def encode (f : Word → Rig) : Encoding where
  left := Queue.Flare.Rounds.left
  right := ⟨[false],by decide⟩
  start u := (f u).westCut
  data u := List.ofFn fun i : Fin ((f u).bound-(f u).westCut).toNat => (f u).start ((f u).westCut+↑i.val)

theorem encoded (f : Word → Rig) (u : Word) : (encode f).row u=(f u).start := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i h
    rw [(f u).west i h]
    simp only [Queue.Flare.Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (f u).westCut+↑(i-(f u).westCut).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [(f u).blank _ (by omega)]
  simp [Period.read]


private theorem strict (c : Clock) (j : Nat) : c.tap j+↑j<c.d := by
  induction j with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ j ih => have := c.decrease j;omega

private theorem reject {c : Clock} {t k m : Nat} {x : Row} {r : Int} {u : Word}
    (q : c.E+t=age k u) (e : Rightmost x (c.row t) r) (b : r≤c.d) (f : c.d≤r+↑k)
    (v : Word) : ¬parse c m x k v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g b
    (by unfold Queue.Binary.bits;omega : k+1≤Queue.Binary.bits c m k v)).mp (by rw [Queue.Binary.digit,Queue.Binary.digit])
  have := strict c (k+1)
  omega

namespace Rig
variable (r : Rig)
def edited (s : Nat) (z : Int) := Queue.Flare.Copy.flip (run r.start s) z
def sample (s : Nat) (z : Int) (k : Nat) : Row :=
  fun i => run (r.edited s z) (r.visit k-s) (i+↑(r.visit k))

theorem changed (s : Nat) (z : Int) (k : Nat) (t : s≤r.visit k) :
    Rightmost (r.sample s z k) (frame r.start (r.visit k)) (z-↑s) := by
  have d : Rightmost (r.edited s z) (run r.start s) z := by
    refine ⟨by simp [edited,Queue.Flare.Copy.flip],?_⟩
    intro i h
    rw [edited,Queue.Flare.Copy.flip,if_neg (by omega)]
  have e := d.after (r.visit k-s)
  rw [←run_add,Nat.add_sub_of_le t] at e
  constructor
  · rw [sample,frame,show z-↑s+↑(r.visit k)=z+↑(r.visit k-s:Nat) by omega]
    exact e.1
  intro i h
  exact e.2 _ (by omega)

theorem displaced (s : Nat) (z : Int) (k : Nat) (l : live r.p r.w k)
    (t : s≤r.visit k) (b : z-↑s≤r.origin) (f : r.origin≤z-↑s+↑k) (m : Nat) (v : Word) :
    ¬parse r.runner m (r.sample s z k) k v=true :=
  reject (Queue.Binary.reaches (c:=r.runner) rfl l).2.1 (r.changed s z k t) b f v


end Rig

end Rule30.Copper.Warp
