import Rule30.QueueDialTideVeto

/-! A meaningful opposite read. On the same Binary clock the adjacent normalized age parses exactly the same tail with a zero head and skips the append. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


def shorter (u : Word) := Binary.elapsed bob (loadXY u) (command u)-2^rank u
def skipped (u : Word) := Depth.pace u*shorter u

theorem reserve (i j : Nat) :
    let u := joined i j
    2^rank u≤Binary.elapsed bob (loadXY u) (command u) := by
  intro u
  obtain ⟨v,e⟩ := Depth.leadingPair i j
  have p : steps (loadXY u) (command u)=true::Depth.rest v := by
    unfold u command;rw [e];exact Depth.before v
  have g : command u+(true::Depth.rest v).length=2*Depth.count u := by
    unfold u command;rw [e];exact (Depth.widths v).1
  have z : 286≤Depth.count u := (width i j).1
  have h := (Depth.bounds (command u) (true::Depth.rest v)).1
  rw [g,show 2*Depth.count u=2*Depth.count u-3+3 by omega,
    Nat.pow_add,←Depth.beat,show 2^3=8 by decide] at h
  have d : age 0 (loadXY u)≤5*Depth.beat u := by
    refine Nat.le_trans (Depth.bounds _ _).2 (Nat.mul_le_mul_left _ ?_)
    rw [Nat.zero_add,←Depth.count]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^rank u≤Depth.beat u :=
    Nat.pow_le_pow_right (by decide) (by unfold rank command Depth.opening;omega)
  change _≤age (command u) (steps (loadXY u) (command u))-age 0 (loadXY u)
  rw [p]
  omega

private theorem other {x : Word} {k r : Nat} {c : Clock}
    (e : c.E+r=age k (true::x)) (b : 2^(k+1)≤r) :
    c.E+(r-2^(k+1))=age k (false::x) := by
  have a : age k (true::x)=age k (false::x)+2^(k+1) := by
    rw [age,age,Nat.pow_succ,←Nat.mul_add,Binary.body,Binary.body]
    congr 1
    simp [Bool.toNat]
    omega
  omega

private theorem halves {c : Clock} {p : CTS.Program} {k t : Nat} {v : Word}
    (a : c.E+t=age k (true::v)) (g : (true::v).length≤Binary.capacity c (raw p).length k)
    (h : Binary.Loaded c p) (l : 2^(k+1)≤t) :
    let x := c.row (t-2^(k+1))
    parse c (raw p).length x k (false::v)=true ∧
      (∀d,Move c (shape p) x d ↔ d=2^k*3) ∧
      Rightmost (c.row t) x (c.tap (k+1)) := by
  intro x
  have e := other a l
  refine ⟨(Binary.parsed c e g ..).mpr ⟨rfl,rfl⟩,?_,Binary.contrast c a e⟩
  intro d
  unfold x
  rw [Binary.rawMove c h e g]
  simp [Binary.cost,Binary.pop,Binary.emit,production,Binary.body]

theorem alternative (i j : Nat) :
    let u := joined i j
    let q := Depth.map u
    let k := command u
    let x := q.runner.row (shorter u)
    ∃v,steps (loadXY u) k=true::v ∧ steps (loadXY u) (k+1)=v++X ∧
      parse q.runner (raw bob).length x k (false::v)=true ∧
      (∀d, Move q.runner (shape bob) x d ↔ d=2^k*3) ∧
      Rightmost (q.runner.row (Binary.elapsed bob (loadXY u) k)) x (tap u) := by
  intro u q k x
  obtain ⟨l,_,_,_,v,h,b⟩ := Depth.executed i j
  have liveAt : live bob (loadXY u) k := fun t g => l t (Nat.lt_succ_of_lt g)
  obtain ⟨_,a,c⟩ := Binary.reaches (c:=q.runner) rfl liveAt
  change q.runner.E+_=age k (steps (loadXY u) k) at a
  change (steps (loadXY u) k).length≤Binary.capacity q.runner (raw bob).length k at c
  change steps (loadXY u) k=true::v at h
  rw [h] at a c
  exact ⟨v,h,b,halves (p:=bob) a c q.loaded (reserve i j)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
