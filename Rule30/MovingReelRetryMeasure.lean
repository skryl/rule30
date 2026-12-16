import Rule30.MovingReelRetryRay

/-! A dyadic witness inside a finite approach run. Its first
bounded levels are physical rank changes. -/
namespace Rule30.MovingReel
open Ruler (frame)

theorem field.residue (j : Nat) :
    let a := (4*↑(128*2^j:Nat):Int)%14
    a=2 ∨ a=4 ∨ a=8 := by
  dsimp only
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

theorem field.changes {x : Row} (s i : Int) (j : Nat) (e : (s-i)%14=0)
    (h : ∀k,i≤k → k≤i+2*↑(128*2^j:Nat) → x k=field s k) :
    frame x (128*2^j) i≠x i := by
  rw [frame,light_cone (y:=field s) (fun k a b => h k (by omega) (by omega)),
    h _ (Int.le_refl _) (by omega),field.orbit,field,field,e,
    show (s+5*↑(128*2^j:Nat)-(i+↑(128*2^j:Nat)))%14=(4*↑(128*2^j:Nat):Int)%14 by omega]
  rcases field.residue j with w|w|w <;> rw [w] <;> decide

namespace Retry
namespace Dock
variable (d : Dock) (v : Bool)

def phase := tune (d.time+24) d.m
def countRow : Row := fun i => if 0≤i then d.initialRow v i else field d.phase i
def floor (j : Nat) : Int := d.phase%14-14*(1+2*↑(128*2^j:Nat))

theorem same (i : Int) (l : 0≤i) : d.countRow v i=d.initialRow v i := by
  rw [countRow,if_pos l]

theorem sample (t : Nat) (i : Int) (l : 0≤i) :
    frame (d.countRow v) t i=run (d.initialRow v) t (i+↑t) :=
  Ruler.same (d.same v) _ _ l

theorem slip (j : Nat) : frame (d.countRow v) (128*2^j) (d.floor j)≠d.countRow v (d.floor j) := by
  apply field.changes d.phase _ j (by unfold floor;omega)
  intro k u b
  rw [countRow,if_neg (by unfold floor at b;omega)]

theorem physical (j : Nat)
    (e : 17*(d.time+24)+2*(128*2^j)+600≤6*d.m) :
    let i := d.phase%14
    frame (d.initialRow v) (128*2^j) i≠d.initialRow v i := by
  have h := (d.passage v).start
  have a (i : Int) (u : dest d.m-16*↑d.m≤i) (w : i≤dest d.m-32) :
      run (d.initialRow v) (d.time+24) i=run (field d.phase) (d.time+24) i := by
    rw [field.orbit,show d.phase+5*↑(d.time+24:Nat)=12+dest d.m by unfold phase tune;omega]
    exact h.segment i u w
  apply field.changes d.phase _ _ (by omega)
  intro k u b
  exact field.band a 0 (Nat.zero_le _) k (by unfold dest;omega) (by unfold dest;omega)

end Dock
end Retry
end Rule30.MovingReel
