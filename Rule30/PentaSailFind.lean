import Rule30.PentaSailWindow

/-! On the fixed panel, compare a pair of readings on the same ray.
There is an exact first mismatch, independent of the starting phase.
Only the proofs use the panel's address lookup table. -/
namespace Rule30.Penta.Sail
open Rotor.Front.Pair.Compass
open Ruler (frame)
set_option Elab.async false

def panel : Queue.Panel := Chime.device [false]
def ray (j : Nat) : Int := -2-↑j
def depth (p : CTS.Program) (t : Nat) := panel.distance (Reed.address p t)
def site (p : CTS.Program) (u : Nat) := ray (index p u)+↑(32*u)
def cell (p : CTS.Program) (x : Row) (u : Nat) := run x (32*u) (site p u)

theorem location (p : CTS.Program) (t : Nat) :
    ray (depth p t)=panel.tap (Reed.address p t) := (panel.geometry _).2.1

theorem range (p : CTS.Program) (t : Nat) :
    depth p t≤64*H p t := by
  have a := panel.active (Reed.address p t) 1
  rw [Nat.mul_one,panel.fromSeed,Ruler.frame,decide_eq_true (by decide : 1%2=1),
    ←location,ray] at a
  have b := (panel.e.start.after (panel.P*H p t+1)).2
  apply Nat.le_of_not_gt
  intro g
  have e := b (-2-↑(depth p t)+↑(panel.P*H p t+1)) (by
    change _<(0:Int)-_
    rw [show panel.P=32 from rfl]
    omega)
  rw [H,a] at e
  contradiction

theorem at_ray (p : CTS.Program) (s t j a : Nat)
    (l : j≤depth p t) (h : a≤3) :
    cell p (panel.stream s) (window p t j a)=
      panel.stream (s+window p t j a) (ray j) := by
  rw [cell,site,(fields p (Nat.le_trans l (range p t)) h).2.1,←panel.clock]
  rfl

theorem west {p : CTS.Program} {t j : Nat} (l : j<depth p t) :
    panel.tap (Reed.address p t)<ray j := by
  rw [←location,ray,ray];omega

def delay (b : Bool) := if b then 3 else 1

theorem pair (p : CTS.Program) (s t j : Nat) (l : j≤depth p t) (b : Bool) :
    cell p (panel.stream s) (window p t j (delay b)) =
      if j=depth p t then !cell p (panel.stream s) (window p t j 0)
      else cell p (panel.stream s) (window p t j 0) := by
  have d : delay b≤3 := by cases b <;> decide
  have g : s+window p t j (delay b) =
      s+window p t j 0+2^(Reed.address p t)*delay b := by
    simp only [window,elapsed,H,Nat.mul_add,Nat.mul_zero]
    omega
  rw [at_ray p s t j _ l d,at_ray p s t j _ l (by decide),g]
  split
  · rename_i h
    rw [h,location,panel.stride,decide_eq_true (show delay b%2=1 by cases b <;> decide),
      Bool.xor_true]
  rename_i h
  exact panel.periodic _ _ _ _ (west (Nat.lt_of_le_of_ne l h))

theorem found (p : CTS.Program) (s t : Nat) :
    cell p (panel.stream s) (window p t (depth p t) 0)=
      Reed.cell p panel (panel.stream s) t := by
  have g : ∃ n, window p t (depth p t) 0=t+2^(Reed.address p t+1)*n := by
    obtain ⟨k,e⟩ := divides p t
    refine ⟨k*t+2*depth p t,?_⟩
    rw [window,floor,e,elapsed,Nat.mul_add (2^(Reed.address p t+1)),
      ←Nat.mul_assoc (2^(Reed.address p t+1)) k,
      Nat.pow_succ _ (Reed.address p t),Nat.add_zero,
      Nat.mul_assoc (2^(Reed.address p t)) 2 (2*depth p t),H]
    rw [show 2*(2*depth p t)=4*depth p t by omega]
    omega
  obtain ⟨n,v⟩ := g
  rw [at_ray p s t _ _ (Nat.le_refl _) (by decide),v,location,
    ←Nat.add_assoc,Reed.cell,panel.clock]
  exact panel.periodic _ _ _ _ (panel.decreasing (by omega))

end Rule30.Penta.Sail
