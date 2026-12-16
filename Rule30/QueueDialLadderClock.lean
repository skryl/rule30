import Rule30.QueueDialLadderSource

/-! The same transmitter as Copper.Flag, using its final high cell
as the 100 header. The two logical strobe scales land on a common
ordinary time and a common pin, independent of the branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
open Compass.Pulse (Word)
open Flare.Focus.Path (live)
open Square (machine)
set_option maxRecDepth 4096
open Fast (Clock)

def product (n : Nat) := epoch n false*epoch n true
theorem oddProduct (n : Nat) : product n%2=1 := by
  rw [product,Nat.mul_mod,odd,odd]

def scale (n : Nat) := Copper.Duo.calibrate (oddProduct n) (700+count n)
def setup (n : Nat) : Copper.Loop.Setup := ⟨count n,(scale n).w,(scale n).positive⟩
def weight (n : Nat) (b : Bool) := (scale n).P*epoch n (!b)
def stride (n : Nat) (b : Bool) := 128*weight n b
def travel (n : Nat) (b : Bool) := stride n b*epoch n b

variable (n : Nat) (b : Bool)

theorem oddWeight : weight n b%2=1 := by
  rw [weight,Nat.mul_mod,(scale n).odd,odd]

theorem positive : 0<stride n b := by
  have := oddWeight n b
  unfold stride;omega

theorem swap : weight n b*epoch n b=(scale n).P*product n := by
  rw [weight,Nat.mul_assoc]
  cases b <;> simp [product,Nat.mul_comm]

set_option exponentiation.threshold 1024 in
theorem sync : 128+travel n b=Copper.Flag.span (setup n) := by
  have h := (scale n).law
  rw [show 700+count n+1=Copper.Flag.rank (count n)+700 by unfold Copper.Flag.rank;omega,
    Nat.pow_add] at h
  change 128+128*weight n b*epoch n b=128*2^Copper.Flag.rank (count n)*2^700*(scale n).w
  rw [Nat.mul_assoc,swap,Nat.add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,h]
  simp only [Nat.mul_assoc]

def old := Copper.Flag.board (setup n) b (oddWeight n b) (Binary.age 0 (tape n b))

def shift (c : Clock) : Clock where
  x := c.x
  d := c.d+16
  P := c.P
  E := c.E
  B j := c.B j+16
  H i l := c.H i (by omega)
  L j := by
    rw [show c.d+16-↑(c.B j+16:Nat)=c.d-↑(c.B j) by omega]
    exact c.L j

def clock := shift (old n b)

theorem retained (c : Clock) (j : Nat) : (shift c).tap j=c.tap j :=
  ((shift c).change j).unique (c.change j)

theorem address :
    (clock n b).tap (count n+1)+↑(travel n b)=31 := by
  have u : (clock n b).tap (count n+1)=(old n b).tap (count n+1) :=
    retained _ _
  have v : (old n b).tap (count n+1)=Copper.Flag.pin (setup n)+128 :=
    Copper.Flag.tap (setup n) b (oddWeight n b) _
  rw [u,v,Copper.Flag.pin,←sync n b];omega

theorem received (i : Int) :
    (clock n b).row (epoch n b) i=
      run (Copper.Flag.start (setup n) b) (Copper.Flag.span (setup n)) (i+↑(travel n b)) := by
  rw [←sync n b,run_add]
  rfl

theorem tap : (clock n b).row (epoch n b) ((clock n b).tap (count n+1))=b := by
  rw [received,address,Copper.Flag.received]

theorem header (c : Clock) (g : Fast.Top c.x c.d Copper.Flag.raw) :
    Binary.Loaded (shift c) machine := by
  have h := g.higher 16
  have r : (List.ofFn fun i : Fin (Fast.raw machine).length =>
    (Copper.Flag.raw>>>16).testBit i.val)=Fast.raw machine := by decide
  apply Eq.trans _ r
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact h i.val

theorem loaded : Binary.Loaded (clock n b) machine :=
  header (old n b) (Copper.Flag.programPresent (setup n) b)

theorem advance (i : Nat) (l : live machine (tape n b) (i+1)) :
    let c := clock n b
    let t := strobe n b i
    let s := state n b i
    Binary.State c s t ∧ Binary.parse c 3 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Binary.Move c [2,1] (c.row t) d ↔ d=k) ∧
      t+k=strobe n b (i+1) ∧ Binary.State c (CTS.next s) (t+k) :=
  Binary.move (loaded n b) rfl l

theorem erased (k : Nat) (w : Word) :
    let x := Copper.Flag.trial (setup n) b
    ¬Binary.parse (clock n b) 3 (fun j => x (j+↑(travel n b))) k (b::w)=true := by
  have e : (clock n b).E+epoch n b=Binary.age (count n) (b::[false]) := rawAge n b
  have h := address n b
  dsimp only
  apply Binary.noHead e
  constructor
  · dsimp only
    rw [h,Copper.Flag.trial,Copper.Flag.switched,if_pos rfl,tap,Copper.Flag.received]
    cases b <;> decide
  intro i l
  dsimp only
  rw [received,Copper.Flag.trial,Copper.Flag.switched,if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
