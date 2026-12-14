import Rule30.Quad.GliderRhythmSeed
import Rule30.Quad.GliderReads

/-!
The terminal decision takes one tick to enter a repeating track.
Its initial left background is a single fixed periodic function
common to all lengths, operands and instructions. The initial
right background is blank.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler
open Courier (Below Track)

def socket (j : Int) := Courier.pull (carton (Courier.bundle false false false) j)
  (fun i => Courier.road 0 (i-j)) j

private theorem bundle (q : Bool) :
    agree 47 (Courier.bundle false false false) (Courier.bundle false false q)=true ∧
    (Courier.bundle false false q).testBit 47=q := by decide +revert +kernel

theorem output {x : Row} {j : Int} {q : Bool} (p : Port x (j+47) q)
    (a : Below x (socket j) (j+47)) :
    Track (frame x 1) j 0 ∧ Courier.Port (frame x 1) j q := by
  have base : Has (socket j) j 47 (Courier.bundle false false false) := by
    intro i hi
    rw [socket,Courier.pull_high _ _ _ _ (by omega),carton,show (j+↑i-j).toNat=i by omega]
  have h : Has x j 48 (Courier.bundle false false q) := by
    intro i hi
    by_cases e : i=47
    · rw [e,show j+↑(47:Nat)=j+47 by omega,p.bit]
      exact (bundle q).2
    rw [a _ (by omega)]
    exact base.replace (Nat.le_refl _) (bundle q).1 i (by omega)
  have send := Courier.emit h
  rw [Bool.false_or,Bool.false_xor] at send
  refine ⟨Track.of_road ?_,send⟩
  intro i hi
  have low : Below (frame (socket j) 1) (fun i => Courier.road 0 (i-j)) j :=
    Courier.pull_low (carton (Courier.bundle false false false) j) (fun i => Courier.road 0 (i-j)) j
  exact (a.tick i (by omega)).trans (low i hi)

def delay (gs : Program) := steps gs+1
def pad (gs : Program) := (7*steps gs+22)%23
def cutoff (gs : Program) := delay gs+pad gs
def target (gs : Program) : Int := -562*↑(pad gs)
def source (gs : Program) : Int := target gs+47+↑(size gs)
def seed (gs : Program) (q : Bool) := start (source gs) gs q (socket (target gs))

theorem release (gs : Program) (q : Bool) :
    let z := frame (seed gs q) (delay gs)
    Track z (target gs) 0 ∧ Courier.Port z (target gs) (fold q gs) := by
  have h := (initial (source gs) gs q (socket (target gs))).finish
  dsimp only at h
  rw [show source gs-↑(size gs)=target gs+47 by unfold source;omega] at h
  rw [seed,delay,add]
  exact output h.1 h.2

theorem even (gs : Program) : steps gs%2=0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | read n b => rw [steps,Op.time,wait];omega
    | test w => rw [steps,Op.time,duration,service];omega

theorem tails (gs : Program) (q : Bool) (i : Int) :
    (i< -562*↑(cutoff gs) → seed gs q i=Courier.road 35 i) ∧
    (source gs+20≤i → seed gs q i=false) := by
  constructor
  · intro hi
    have x := (release gs q).1.rewind
    have eq : target gs-562*↑(delay gs)=0-562*↑(cutoff gs) := by
      unfold target cutoff;omega
    rw [eq] at x
    have y : Track (Courier.road 35) 0 35 := Track.of_road (by intro k _;rw [Int.sub_zero])
    have z := y.skip (cutoff gs)
    have e : (0+35*delay gs)%46=(35+36*cutoff gs)%46 := by
      have u := even gs
      unfold cutoff pad delay
      omega
    exact ((x.align e).read i (by omega)).trans (z.read i (by omega)).symm
  intro hi
  rw [seed,start,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem forever (gs : Program) (q : Bool) (i : Nat) :
    let t := delay gs+424*i
    let k := target gs-562*↑i
    let x := frame (seed gs q) t
    x (k+45)=fold q gs ∧ x (k-1)=true ∧ frame x 31 (k-1)=true ∧
      frame x 32 (k-1)=(!(fold q gs)) ∧ frame x 33 (k-3)=(!(fold q gs)) := by
  obtain ⟨a,b⟩ := release gs q
  have r := a.recurring b i
  dsimp only at r ⊢
  rw [←add] at r
  exact r

end Rule30.Quad.Glider.Rhythm
