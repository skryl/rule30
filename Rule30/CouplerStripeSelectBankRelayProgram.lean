import Rule30.CouplerStripeSelectBankRelayMatch
import Rule30.CouplerStripeSelectBankRelayLock

/-! One receiver mode, four independent operand combinations.
The waiting stretches are compared by a single temporal translation.
Every value here is a cell in an ordinary Rule 30 trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Trio (bit)

structure Write (x : Row) (i j u d : Nat) (q r z m : Bool) : Prop where
  values : Rail.inputs x i j u d q r z
  state : mode x j (u+d)=m
  updated : Trio.bit x j (u+d+1)=((q ^^ z) ^^ r)
  pair : memory x j (u+d+2)=result m (q ^^ z) r
  matched : r=false → Visit x j (u+d+1) (q ^^ z) m
  armed : m=true → Visit x j (u+d+1) ((q ^^ z) ^^ r) true

def Program (x : Row) (s i j p h u d : Nat) (z m : Bool) :=
  ∀q r : Bool, ∃v : Nat,Rail.choices p h v ∧
    ∀k : Nat,
      let w := v+(h+h)*k
      Rail.tracking x s i w (Trio.bit x i u ^^ q) ∧ Write x i j (u+w) d q r z m

variable {x : Row} {s i j p h u v d : Nat} {q r z m : Bool}

theorem write (g : Source x s j h) (l : s≤u+d)
    (b : Rail.inputs x i j u d q r z) (e : mode x j (u+d)=m) :
    Write x i j u d q r z m := by
  have c : ray x (u+d) j=r := b.2.1
  have f : feed x (u+d) j=(q ^^ z) := b.2.2
  have a : Trio.bit x j (u+d+1)=((q ^^ z) ^^ r) := by
    rw [Trio.bit,Carrier.advance,g.zero _ l,c,localRule,Bool.false_or]
    exact congrArg (· ^^ r) f
  refine ⟨b,e,a,?_,?_,?_⟩
  · rw [operation g l,c,f,e]
  · intro w
    rw [←f,←e]
    exact records g l (c.trans w)
  intro w
  exact attempt g (by omega) _ true ⟨a,marker.mp (e.trans w)⟩

theorem run (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s+h≤u) (e : mode x j (u+d)=mode x j (u+d+p))
    (f : feed x (u+d) j≠feed x (u+d+p) j) :
    Program x s i j p h u d (Trio.bit x i u ^^ feed x (u+d) j) (mode x j (u+d)) := by
  intro q r
  obtain ⟨b,c,_,w,k⟩ := Rail.sender a (u:=u) (d:=d) (by omega) f q
  obtain ⟨v,n,_,t⟩ := Rail.receiver a (u:=b) (by omega) w k r
  have y : Rail.choices p h (v-u) := by unfold Rail.choices;omega
  have eq : u+(v-u)=v := Nat.add_sub_of_le (by omega)
  refine ⟨v-u,y,?_⟩
  intro k
  refine ⟨Rail.track a (u:=u) (q:=q) y (by omega) (by rw [eq];exact t.1) k,?_⟩
  dsimp only
  apply write g (by omega)
  · rw [←Nat.add_assoc,eq]
    exact Rail.again a (u:=v) (by omega) t k
  rw [show u+(v-u+(h+h)*k)+d=u+d+(v-u+(h+h)*k) by omega]
  exact retain a g (by omega) e y k

theorem program (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s+h≤u) (b : p%2=0) (d : Nat) :
    ∃v,u≤v ∧ v<u+p+j ∧ ∃z m, Program x s i j p h v d z m := by
  obtain ⟨y,c,t,e,f⟩ := find a g (u:=u+d) (by omega) b
  refine ⟨y-d,by omega,by omega,_,_,run a g (by omega) ?_ ?_⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  rwa [Nat.sub_add_cancel (by omega)]

end Rule30.WriteChain.Select.Bank.Relay
