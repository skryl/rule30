import Rule30.CompassQueueFlarePort
import Rule30.WatchHeadSirenOrigin

/-! Every armed left exterior supports the Queue calibration.
The five-site word beginning at phase 24 occurs only once in
the 143-cell period. A dyadic delay in moving coordinates displaces
that word by a nonzero residue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Pulse (Word)
open CTS (Program initial next)
open Plan (Target)
open Ruler (frame)
open Tower (reference)

theorem Base.below {x : Row} {a p : Int} (g : Base x a p) (t : Nat) (i : Int)
    (b : i+↑t<a) : run x t i=bit (p+(i-a)+39*↑t) := by
  induction t generalizing i with
  | zero => rw [run,g _ (by omega),Int.natCast_zero,Int.mul_zero,Int.add_zero]
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show p+(i-1-a)+39*↑t=p+(i-a)+39*↑t-1 by omega,
      show p+(i+1-a)+39*↑t=p+(i-a)+39*↑t+1 by omega,tick]
    congr 1
    omega

def probe (r : Int) : Int :=
  if bit (24+r)≠bit 24 then 0 else
  if bit (25+r)≠bit 25 then 1 else
  if bit (26+r)≠bit 26 then 2 else
  if bit (27+r)≠bit 27 then 3 else 4

theorem small (r : Int) : probe r≤4 := by
  unfold probe
  repeat' first | split | omega

set_option maxHeartbeats 1000000 in
private theorem test : ∀ j : Fin 143,j.val≠0 →
    bit (24+probe j.val+↑j.val)≠bit (24+probe j.val) := by decide +kernel

theorem odd (j : Nat) : (40*(↑(2^j:Nat):Int))%143≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

def inspect (a : Int) (t : Nat) : Int :=
  a-23-143*(↑t+1)+probe ((40*↑t)%143)

theorem deep (a : Int) (t : Nat) : inspect a t+2*↑t<a := by
  have u := small ((40*↑t)%143)
  unfold inspect
  omega

theorem interior (a : Int) (t : Nat) : inspect a t<a := by
  have z := deep a t
  omega

theorem Base.changed {x : Row} {a : Int} (g : Base x a 47) (j : Nat) :
    let t := 2^j
    frame x t (inspect a t)≠x (inspect a t) := by
  let t := 2^j
  have l := deep a t
  have f := interior a t
  let r := (40*↑t:Int)%143
  let k : Fin 143 := ⟨r.toNat,by unfold r;omega⟩
  have e : (k.val:Int)=r := by dsimp [k,r];omega
  have nz : k.val≠0 := by have f := odd j;change r≠0 at f;omega
  have u := test k nz
  rw [e] at u
  change frame x t (inspect a t)≠x (inspect a t)
  rw [frame,g.below _ _ (by omega),g _ (by omega),
    same (j:=24+probe r+r) (by unfold inspect r;omega),
    same (i:=47+(inspect a t-a)) (j:=24+probe r) (by unfold inspect r;omega)]
  exact u

structure Mount (p : Program) (w : Word) where
  x : Row
  n : Nat
  k : Nat
  d : Int
  armed : Armed x (site n)
  gap : site n≤d+(panel p).tap k
  keep : ∀ i≥(panel p).tap k,x (d+i)=install p 0 w i

namespace Mount
variable {p : Program} {w : Word} (m : Mount p w)

def lead := site m.n-m.d

theorem base : Base (reference m.x m.d) m.lead 47 := by
  intro i hi
  rw [reference,m.armed.1 _ (by unfold lead at hi;omega)]
  congr 1
  unfold lead
  omega

def splice : Splice where
  u := reference m.x m.d
  q := panel p
  E := launch 0 w
  k := m.k
  h := m.keep
  B j := ((panel p).tap m.k-inspect m.lead ((panel p).P*2^j)).toNat
  L j := by
    rw [Tower.double]
    have z := interior m.lead (2^(Tower.bits p+j))
    have v : m.lead≤(panel p).tap m.k := by have := m.gap;unfold lead;omega
    rw [show (panel p).tap m.k-↑((panel p).tap m.k-inspect m.lead
      (2^(Tower.bits p+j))).toNat=inspect m.lead (2^(Tower.bits p+j)) by omega]
    exact m.base.changed _

def clock := Tower.origin m.splice

theorem enabled : m.clock.Enabled p := ⟨rfl,rfl⟩

theorem start : m.clock.deck 0 w=reference m.x m.d := Tower.loaded _ rfl

theorem running (t : Nat) (i : Int) :
    frame m.splice.u t i=run m.x t (m.d+i+↑t) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Int.natCast_zero,Int.add_zero,run];rfl
  | succ t ih =>
    rw [frame,run,Rule30.step]
    have a (j : Int) := ih (j-↑t)
    simp only [frame,Int.sub_add_cancel] at a
    rw [a,a,a,run,Rule30.step]
    congr 2 <;> omega

theorem installed (j : Nat) (i : Int) :
    m.clock.row (launch 0 w+j) i=
      run m.x ((panel p).P*j) (m.d+i+↑((panel p).P*j)) := by
  rw [←m.running]
  exact congrFun (Tower.aligned m.splice j) i

theorem observer {p : Target} (e : Mount p.prog w) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ j,e.clock.Report p.prog.size (data p.prog).length p.mark.val j (reference e.x e.d) := by
  rw [←e.start]
  exact e.clock.marked e.enabled w

end Mount
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
