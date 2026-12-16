import Rule30.QueueDialChorusBand
import Rule30.QueueVetoDeliverySaved

/-! One plate tuned to the common prefix, one moving clock and an independent splice for the desired late rank. Only the final elapsed cost uses a future source date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096


open QueueVeto.Delivery (Job)
variable (w : Word) (d : Nat)

def epoch := age 0 (stock w)
def base := {q.clock with E:=epoch w}
def stamp := Binary.elapsed machine (stock w)
def reference := age (early w d) fixed-epoch w
def prior : Job where
  c := base w
  dyad := q.dyad
  i := early w d
  t := q.period*reference w d
  a := true
  b := true

private theorem safeEq (t : Job) (a : t.c.d=0) (b : t.c.x=q.base) :
    ∀i>(↑q.width:Int),t.clock.x i=false := by
  intro i l
  have g := t.inside
  rw [a] at g
  have h := Int.lt_trans g (Int.lt_of_le_of_lt (Int.ofNat_nonneg _) l)
  exact (t.upper i h).trans (by rw [b];exact q.north i (Int.le_of_lt l))

def line : Line where
  c := (prior w d).clock
  k := late w d
  elapsed := stamp w (late w d)
  hi := ↑q.width
  bound := Int.ofNat_nonneg _
  blank := safeEq (prior w d) rfl rfl
  period := q.dyad

def row := (line w d).row
def clock := (line w d).clock
def launch := (line w d).tick
def tip := (line w d).wire.tip
def report := (line w d).wire.report
def moment := q.period*stamp w (early w d)

theorem loaded : Binary.Loaded (clock w d) machine := by
  apply Line.table
  apply Job.loaded
  rw [Binary.Loaded,Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change q.base (0+↑i)=_
  rw [Int.zero_add,Copper.GuardFork.Socket.base,if_neg (by omega),show ((↑i:Int)).toNat=i by omega]
  change ((Fast.raw machine)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (p : w≠[]) (i : Nat) :
    let c := clock w d
    let t := stamp w i
    let z := now w i
    Binary.State c z t ∧ Binary.parse c q.width (c.row t) i z.tape=true ∧
      ∃ k,0<k ∧ (∀j,Binary.Move c (Fast.shape machine) (c.row t) j ↔ j=k) ∧
        t+k=stamp w (i+1) ∧ Binary.State c (CTS.next z) (t+k) :=
  Binary.move (loaded w d) rfl (infinite p _)

theorem time (p : w≠[]) (i : Nat) : epoch w+stamp w i=age i (now w i).tape :=
  (Binary.reaches (c:=base w) rfl (infinite p i)).2.1

theorem initial (j : Nat) (h : (stock w).length+3≤j) :
    epoch w≤2^j := by
  have u := (Binary.bounds (stock w)).2
  have t := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [show (stock w).length+3=(stock w).length+1+1+1 by omega,Nat.pow_succ,Nat.pow_succ] at t
  rw [epoch,age,Nat.pow_zero,Nat.one_mul]
  have := Nat.two_pow_pos ((stock w).length+1)
  omega

theorem front (p : w≠[]) :
    ∃v : Word,(now w (late w d)).tape=seen w::v ∧
      epoch w+stamp w (late w d)=age (late w d) (seen w::v) := by
  obtain ⟨v,_,e⟩ := pair (d:=d+6) (i:=48) (by have := room d;omega) p
  exact ⟨_,e,by rw [time w p,late,e]⟩

theorem current (p : w≠[]) : (line w d).beam 0=seen w := by
  obtain ⟨_,_,e⟩ := front w d p
  have h := initial w (late w d) (by have := indices w d;omega)
  exact (line w d).launched (by change epoch w≤7*2^late w d;omega) e

private theorem bounded (s : Line) : ∀i>s.hi-s.shift,s.row i=false := by
  intro i h
  have t : s.hi<s.shift+i := by omega
  have g := s.inside
  have a := s.bound
  rw [Line.row,Copper.place,s.equal _ (by omega),s.blank _ t]

theorem ends :
    Lower (row w d) (-328) 0 ∧ ∀i>(↑q.width:Int)-(line w d).shift,row w d i=false :=
  ⟨(line w d).west,bounded (line w d)⟩

theorem first (p : w≠[]) :
    Watched.alarm.eventually (row w d) ↔ true∈w := by
  rw [row,(line w d).assembled (current w d p),Collision.Wire.announce,seen,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
