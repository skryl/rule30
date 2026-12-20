import Rule30.LampStopOctaveRankLiteral
import Rule30.TrackSpoolQuotientDelaySpreadAdjust

/-!
Four independent dynamic slots suffice to load the adjacent
operands. Any further weighted data add to the high quotient.
A fixed alignment depends on the weights, never their data.
-/
namespace Rule30.LampStop.Octave.Rank.Literal.Board
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace.Halve (value)
open Ruler (frame)
set_option maxHeartbeats 3000000

def raised : Code → Code
  | [] => []
  | (i,b)::q => (4096*i,b)::raised q
def fields (a d v w : Bool) (q : Code) :=
  (1,!a)::(1536,!d)::(3072,!v)::(2048,!w)::(1024,false)::raised q
def pack (a d v w : Bool) (q : Code) := Spread.align (fields a d v w q) 11
def port (y : Row) : Row := fun i =>
  if i< -31 then y i else plate.testBit (i+31).toNat
def install (y : Row) (u : Code) := Pace.Halve.board (port y) 164 u
def count (u : Code) := Pace.age u+value u/2
def date (u : Code) := 146+68*count u

theorem high (q : Code) :
    bound (raised q)=4096*bound q ∧ sum (raised q)=4096*sum q := by
  induction q with
  | nil => decide
  | cons a q ih =>
    obtain ⟨k,b⟩ := a
    cases b <;> simp only [raised,bound,sum,ih.1,ih.2,Nat.mul_add] <;> simp

theorem amount (a d v w : Bool) (q : Code) :
    value (pack a d v w q)=a.toNat+2*index d v w+4096*value q := by
  have z := fit q
  rw [pack,(Spread.neutral _ _).2,value,fields]
  simp only [bound,sum,(high q).1,(high q).2]
  unfold value index Routed.index Next.index slots
  cases a <;> cases d <;> cases v <;> cases w <;> simp <;> omega

theorem phase (a d v w : Bool) (q : Code) :
    let u := pack a d v w q
    Half.parity (value u)=a ∧
    count u=Pace.age u+index d v w+2048*value q ∧
    count u%2048=index d v w%2048 := by
  obtain ⟨k,e⟩ := (Spread.neutral (fields a d v w q) 11).1
  dsimp only
  have z : Pace.age (pack a d v w q)=2048*k := e
  rw [count,amount,z,Half.parity]
  cases a <;> simp <;> omega

theorem exterior (y : Row) (u : Code) :
    (∀i,i< -31 → install y u i=y i) ∧
    ∀i,Pace.top 164 u+2521≤i → install y u i=false := by
  obtain ⟨l,r⟩ := Pace.Halve.exterior (port y) 164 u
  refine ⟨?_,r⟩
  intro i e
  rw [install,l i (by omega),port,if_pos e]

theorem placed (y : Row) (u : Code) : Strip (install y u) (-31) 31 plate := by
  intro i l
  rw [install,(Pace.Halve.exterior (port y) 164 u).1 _ (by omega),port,
    if_neg (by omega),show ((-31:Int)+↑i+31).toNat=i by omega]

theorem run (y : Row) (a d v w : Bool) (q : Code) :
    let u := pack a d v w q
    let x := frame (install y u) (date u)
    Routed.Run x a false false d v ∧ Stages x a d v w ∧
    ∀e,Routed.Run (put x 8 e) e false false d v ∧ Stages (put x 8 e) e d v w := by
  let u := pack a d v w q
  obtain ⟨e,_,p⟩ := phase a d v w q
  have h := (Pace.Halve.quotient (port y) 164 u).1
  have r := Pace.Charge.large (port y) 164 u
  change Half.parity (value u)=a at e
  rw [e] at r
  exact handoff (placed y u) h r p

end Rule30.LampStop.Octave.Rank.Literal.Board
