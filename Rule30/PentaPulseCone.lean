import Rule30.PentaPulseWidth
import Rule30.Locality

/-! At a scheduled report the live queue is long. Every ray through
its first third already lies in a thin neighborhood of the maximal
eastward speed, uniformly in the program and input. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)

theorem volume (w : List Bool) : 2^(2*w.length) ≤ body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^2=4 by rfl,body]
    omega

theorem tap_bounds (c : CTS.Program) (w : List Bool) (r : Nat) :
    -(2*↑((board c w).P*2^r)+2) ≤ (board c w).tap r ∧ (board c w).tap r<0 := by
  let q := board c w
  have k : q.e.site = 0 := rfl
  have hi := q.geometry r
  have a := q.active r 1
  rw [Nat.mul_one,q.fromSeed,Ruler.frame,decide_eq_true (by decide : 1%2=1)] at a
  have b := (q.e.start.after (q.P*2^r+1)).2
  change -(2*↑(q.P*2^r)+2) ≤ q.tap r ∧ q.tap r<0
  constructor
  · apply Int.le_of_not_gt
    intro z
    have e := b (q.tap r+↑(q.P*2^r+1)) (by omega)
    rw [a] at e
    contradiction
  unfold Rotor.Front.Pair.Compass.Tally.Board.source at hi
  omega

def margin (j : Nat) : Nat := 2^(4^j)

theorem margin_pos (j : Nat) : 0<margin j := Nat.two_pow_pos _

theorem margin_bound (j : Nat) : j<margin j := by
  have a : (2:Nat)^j≤4^j := Nat.pow_le_pow_left (by decide) _
  exact Nat.lt_trans (Nat.lt_of_lt_of_le Nat.lt_two_pow_self a) Nat.lt_two_pow_self

theorem reserve_time (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State)
    (j r : Nat) (l : r≤3*tick j+(line source (input a s) (tick j)).length) :
    8*(margin j * margin j)*((board c (input a s)).P*2^r) ≤
      Observer.opened c source (input a s) (tick j) := by
  let q := board c (input a s)
  let n := tick j
  let w := line source (input a s) n
  have b : 527*(4*4^j)≤w.length := width a s j
  change r≤3*n+w.length at l
  have pk : 0<(4:Nat)^j := Nat.pow_pos (by decide)
  have f : 3+4^j+4^j+r≤3*n+2*w.length := by omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) f
  rw [Nat.pow_add 2 (3*n)] at z
  have u := Nat.le_trans z (Nat.mul_le_mul_left _ (volume w))
  rw [Nat.pow_add 2 (3+4^j+4^j),Nat.pow_add 2 (3+4^j),Nat.pow_add 2 3] at u
  have o := Nat.mul_le_mul_left q.P u
  rw [Observer.opened,(Observer.ready ..).1,formula]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  refine Nat.le_trans (Nat.le_of_eq ?_) o
  change 8*(margin j * margin j)*(q.P*2^r)=q.P*(8*margin j*margin j*2^r)
  have permute (g p z : Nat) : 8*(g*g)*(p*z)=p*(8*g*g*z) := by ac_rfl
  exact permute _ _ _


private theorem small {g u : Nat} (a : 0<g) (b : 0<u) :
    g*(2*u+2+g) < 8*(g*g)*u := by
  have c : g≤g*g := Nat.le_mul_of_pos_left g a
  have e := Nat.mul_le_mul_right u c
  have f : g*g≤g*g*u := Nat.le_mul_of_pos_right _ b
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm g 2,Nat.mul_assoc 8]
  omega

private theorem near {g u t : Nat} {r : Int} (a : 0<g) (b : 0<u)
    (c : -(2*↑u+2)≤r) (d : 8*(g*g)*u≤t) :
    (g:Int)*(↑t-(r+↑t)+↑g)<↑t := by
  have e : (g:Int)*↑(2*u+2+g)<↑t := by
    rw [←Int.natCast_mul]
    exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (small a b) d)
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) e

def Place (x : Int) (t j : Nat) :=
  (margin j:Int)*(↑t-x+↑(margin j)) < ↑t

theorem swept (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State) (j : Nat)
    {t r : Nat} (after : Observer.opened c source (input a s) (tick j) ≤ t)
    (rank : r≤3*tick j+(line source (input a s) (tick j)).length) :
    Place ((board c (input a s)).tap r + ↑t) t j := by
  let q := board c (input a s)
  exact near (margin_pos j) (Nat.mul_pos (q.e.positive _) (Nat.two_pow_pos _))
    (tap_bounds c (input a s) r).1 (Nat.le_trans (reserve_time c a s j r rank) after)

def time (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State) (j : Nat) :=
  Observer.headDate c source (input a s) (tick j)

def site (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State) (j : Nat) :=
  Observer.headSite c source (input a s) (tick j)

theorem speed (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State) (j : Nat) :
    Place (site c a s j) (time c a s j) j := by
  apply swept c a s j (r:=3*tick j+1)
  · exact Nat.le_add_right _ _
  exact Nat.add_le_add_left (List.length_pos_iff.mpr (live a s _)) _

end Rule30.Penta.Pulse
