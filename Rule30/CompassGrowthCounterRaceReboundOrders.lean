import Rule30.CompassGrowthCounterRaceReboundProgram

/-!
The moving reader starts at the origin. Its only absolute
position test is coincidence with the fixed site −1. Each
instruction specifies a duration and a signed displacement,
both bounded by 1161.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

structure Order where
  pc : Pc
  lag : Nat
  displacement : Int
  deriving DecidableEq,Repr

def ticket (r : Fin 3) : Order := ⟨.back,17+572*r.val,17-286*(r.val:Int)⟩

def issue (pc : Pc) (j : Int) (z : Row) : Order :=
  match pc with
  | .enter => if z (j+11) then ⟨.drain 0,424,0⟩ else ⟨.beginY,25,0⟩
  | .drain r => if z (j+5) then
      ⟨if z (j+4) then .stop else .grow,1,0⟩
    else ⟨.drain (Cancel.Feedback.advance r),11,0⟩
  | .grow => ⟨.grow,1,0⟩
  | .beginY => if z (j+2) then ⟨.debit 1,268,268⟩ else ⟨.stop,1,0⟩
  | .debit r => if z (j+29) then ticket r else
      if r=2 then ⟨.credit,1,1⟩ else ⟨.debit (nextDigit r),286,286⟩
  | .credit => if z (j+29) then ⟨.debit 0,285,285⟩ else ⟨.credit,1,0⟩
  | .back => if j= -1 then ⟨.beginY,1,1⟩ else ⟨.refill,1,-1⟩
  | .refill => ⟨.back,857,-857⟩
  | .stop => ⟨.stop,1,0⟩

def Valid (o : Order) :=
  0<o.lag ∧ o.lag≤1161 ∧ -↑o.lag≤o.displacement ∧ o.displacement≤↑o.lag

theorem bounded (pc : Pc) (j : Int) (z : Row) : Valid (issue pc j z) := by
  cases pc <;> simp [issue,Valid,ticket] <;> (repeat' split) <;> simp <;> omega

def Follows (pc : Pc) (j : Int) (z : Row) (pc' : Pc) (j' : Int) (k : Nat) :=
  ∃d : Int,issue pc j z=⟨pc',k,d⟩ ∧ j+d=j'

def out (i : Nat) : Int := 286*(i:Int)-18
def west (m i : Nat) : Int := 858*((↑(m/3:Nat):Int)-↑i)-1

theorem outPin (i : Nat) : out i+29=pin i := by unfold out pin;omega
theorem outNext (i : Nat) : out i+1+29=pin i+1 := by unfold out pin;omega
theorem outStep (i : Nat) : out i+286=out (i+1) := by unfold out;omega
theorem scanStep (i : Nat) : scan i+286=scan (i+1) := by unfold scan;omega
theorem scanHome (m : Nat) : scan m+(ticket (digit m)).lag=home m 0 := by
  dsimp [scan,ticket,digit,home]
  omega

theorem outHome (m : Nat) : out m+(ticket (digit m)).displacement=west m 0 := by
  dsimp [out,ticket,digit,west]
  omega

theorem homeStep (m i : Nat) : home m i+858=home m (i+1) := by unfold home;omega
theorem westStep (m i : Nat) : west m i-858=west m (i+1) := by unfold west;omega
theorem homeEnd (m : Nat) : home m (m/3)+1=next m+25 := by unfold home next;omega
theorem westEnd (m : Nat) : west m (m/3)= -1 := by unfold west;omega
theorem met (m i : Nat) : west m i= -1 ↔ i=m/3 := by unfold west;omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
