import Rule30.TrackSpoolSpindleWatchCause
import Rule30.TrackSpoolSpindleReelFixed

/-!
Place one stage before every input lane of the actual eight-rule
decoder. A common depth synchronizes all arrivals. Gates, residents
and drive letters can vary independently from lane to lane.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
open Rule30.Forward (Op)
open Reel (Plan span atLane)
set_option maxHeartbeats 6500000
set_option maxRecDepth 5500

structure Control where
  drive : Bool
  resident : Bool
  gates : Nat → Op

def part (k : Nat) (s : Control) : Stage := ⟨s.resident,s.gates,k⟩
def value (k : Nat) (s : Control) := (part k s).eval s.drive
def turns (k : Nat) := 13*k+16
def elapsed (k : Nat) := time (turns k+1)
def offset (k : Nat) := 549+456*(4*k+3+1)+34
def pilot (k : Nat) (b : Bool) : Control := ⟨b,turn false (turns k),fun _ => Thread.hold⟩
def inputWord (k : Nat) (u : List Control) := u.map (value k)
def padded (n k : Nat) (u : List Control) :=
  u++List.replicate (Burst.padding n+1) (pilot k false)
def scale (D : Plan) (k : Nat) := D.width+(2*elapsed k+38)/39
def side (P : Word) (n k : Nat) (D : Plan) := Reel.span P n (scale D k)
def initial (P : Word) (n k : Nat) (D : Plan) (i : Nat) :=
  atLane P n (scale D k) i+↑(offset k)
def commands (P : Word) (n : Nat) (D : Plan) (i : Nat) := Reel.codes P i 0 n (D.ops i)

def cells (P : Word) (n k : Nat) (D : Plan) (i : Nat) (s : Control) (r : Nat) :=
  let b := side P n k D
  if r<b then
    if b-1-r<offset k+StripPlan.width (commands P n D i) then
      (part k s).pack (StripPlan.bits (commands P n D i)) (b-1-r)
    else false
  else (letter s.drive).testBit (r-b)

def bank (P : Word) (n k : Nat) (D : Plan) (u : List Control) : Row := fun j =>
  let d : Int := ↑(offset k)
  if j<d then false else
  let p := Reel.pitch P n (scale D k)
  let i := (j-d).toNat/p
  match (padded n k u)[i]? with
  | none => false
  | some s => cells P n k D i s ((j-d).toNat%p)

theorem period (k : Nat) (b : Bool) : value k (pilot k b)=b := by
  have t (a : Bool) (r : Nat) : turn (!a) r=(!turn a r) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [turn,turn,ih]
  have m (r : Nat) : turn (turn false r) r=false := by
    induction r with
    | zero => rfl
    | succ r ih => rw [turn,turn,t,ih];rfl
  have f (n : Nat) : Thread.folded b (fun _ => Thread.hold) n=b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change Forward.act Thread.hold (Thread.folded b (fun _ => Thread.hold) n)=b
      rw [ih]
      cases b <;> rfl
  change (turn (turn false (turns k)) (turns k) ^^
    Thread.folded b (fun _ => Thread.hold) (4*k+3))=b
  rw [m,f,Bool.false_xor]

theorem mapped (n k : Nat) (u : List Control) :
    (padded n k u).map (value k)=Reel.padded (inputWord k u) n := by
  rw [padded,List.map_append,List.map_replicate,period]
  rfl

variable {P : Word} {n k i r : Nat} {D : Plan} {s : Control} {u : List Control}

theorem room (P : Word) (n k : Nat) (D : Plan) (i : Nat) :
    offset k+StripPlan.width (commands P n D i)≤side P n k D ∧
    side P n k D+8=Reel.pitch P n (scale D k) := by
  rw [commands,Reel.size,D.size]
  unfold side Reel.pitch Reel.span scale elapsed time turns offset
  omega

theorem cell (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s)
    (l : r<Reel.pitch P n (scale D k)) :
    bank P n k D u (↑(offset k)+↑(r+Reel.pitch P n (scale D k)*i:Nat))=
      cells P n k D i s r := by
  have f : ((↑(offset k):Int)+↑(r+Reel.pitch P n (scale D k)*i:Nat)-↑(offset k)).toNat=
      r+Reel.pitch P n (scale D k)*i := by omega
  simp only [bank]
  rw [if_neg (by omega),f]
  simp only [Nat.add_mul_div_left _ _ (Reel.pitchPos ..),Nat.div_eq_of_lt l,Nat.zero_add,h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem ready (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) :
    let x := bank P n k D u
    let j := initial P n k D i
    X x j s.drive ∧
    Stock x j ((part k s).pack (StripPlan.bits (commands P n D i)))
      ((part k s).width+StripPlan.width (commands P n D i)) := by
  obtain ⟨l,p⟩ := room P n k D i
  dsimp only
  constructor
  · intro r a
    have q := cell P D h (r:=r+side P n k D) (by omega)
    rw [cells,if_neg (by omega),Nat.add_sub_cancel] at q
    simp only [Int.natCast_add,Int.natCast_mul,side] at q
    rw [initial,atLane]
    refine Eq.trans (congrArg (bank P n k D u) ?_) q
    omega
  intro r a
  change r<offset k+StripPlan.width (commands P n D i) at a
  have q := cell P D h (r:=side P n k D-1-r) (by omega)
  rw [cells,if_pos (by omega),show side P n k D-1-(side P n k D-1-r)=r by omega,if_pos a] at q
  simp only [Int.natCast_add,Int.natCast_mul] at q
  rw [initial,atLane]
  refine Eq.trans (congrArg (bank P n k D u) ?_) q
  unfold side at l ⊢
  omega

end Rule30.TrackSpool.Spindle.Watch
