import Rule30.PentaTollSwiftWakeWindowCount
import Rule30.PentaTollSwiftWakeJoin

/-!
At the second tick of each window two adjacent sites implement an
ordinary binary increment. The update holds for all four settings of
these cells at the writing instant. All sites farther west may be
arbitrary. At just one of the sites, two successive ticks instead
show increasing or decreasing pairs depending on the original input.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
open Transit.Front
open Rule30.Packet (evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000

def neighbor (x : Row) (m : Nat) := run x (date m 1) (site m+1)
def pair (x : Row) (m : Nat) := (raw x m 0).toNat+2*(raw x m 1).toNat
def adjacent (x : Row) (m : Nat) := (neighbor x m).toNat+2*(raw x m 1).toNat

variable {x : Row} {q b : Bool}

theorem start (e : Loaded x q b) :
    raw x 0 0=(!(q && b)) ∧ raw x 0 1=(q ^^ b) ∧ neighbor x 0=(q || b) := by
  refine ⟨e.physical.1,e.physical.2.1,?_⟩
  exact (e.bit 2 4).trans (by cases q <;> cases b <;> decide +kernel)

private theorem lowStep (e : Loaded x q b) (t : Nat) :
    Ruler.frame x (t+64) 4=(!Ruler.frame x t 4) := by
  have a : Rightmost (Ruler.frame x 64) x 4 := e.tap ⟨6,by decide⟩
  rw [Nat.add_comm,Ruler.add]
  exact (show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ (Ruler.front a t).1

private theorem highStep (e : Loaded x q b) (t : Nat) :
    Ruler.frame x (t+128) 3=(!Ruler.frame x t 3) := by
  have a : Rightmost (Ruler.frame x 128) x 3 := e.tap ⟨7,by decide⟩
  rw [Nat.add_comm,Ruler.add]
  exact (show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ (Ruler.front a t).1

theorem nearby (x : Row) (m : Nat) :
    neighbor x m=Ruler.frame x (date m 1) 4 := by
  rw [neighbor,Ruler.frame,show 4+↑(date m 1)=site m+1 by unfold site date;omega]

private theorem flip4 (e : Loaded x q b) (m t : Nat) :
    Ruler.frame x (t+width m) 4=(!Ruler.frame x t 4) := by
  rw [show t+width m=t+64+64+64+256*m by unfold width;omega,
    e.repeats _ _ 4 (by decide),lowStep e,lowStep e,lowStep e,Bool.not_not]

theorem low (e : Loaded x q b) (m : Nat) :
    raw x (m+1) 0=(!raw x m 0) ∧ neighbor x (m+1)=(!neighbor x m) := by
  rw [framed,framed,nearby,nearby,show 4-↑(0:Nat)=(4:Int) by decide]
  have g (i : Nat) : date (m+1) i=date m i+width m := by
    rw [date,date,step]
    omega
  rw [g,g,flip4 e,flip4 e]
  exact ⟨rfl,rfl⟩

theorem bitTwo (e : Loaded x q b) (m : Nat) :
    raw x (m+2) 1=(!raw x m 1) := by
  have v : date (m+2) 1=date m 1+128+256*(2*m+2) := by
    rw [date,date,step (m+1),step m]
    unfold width
    omega
  rw [framed,framed,show 4-↑(1:Nat)=(3:Int) by decide,v,e.repeats _ _ 3 (by decide),highStep e]

theorem high (e : Loaded x q b) (m : Nat) :
    raw x (m+1) 1=(raw x m 1 ^^ neighbor x m) := by
  induction m with
  | zero =>
    rw [(start e).2.1,(start e).2.2]
    exact (e.bit 194 3).trans (by cases q <;> cases b <;> decide +kernel)
  | succ m ih =>
    rw [bitTwo e,ih,(low e m).2]
    exact (show ∀ a c : Bool, (!a)=((a ^^ c) ^^ !c) by decide) _ _

theorem increments (e : Loaded x q b) (m : Nat) :
    adjacent x (m+1)=(adjacent x m+1)%4 := by
  rw [adjacent,adjacent,(low e m).2,high e]
  cases neighbor x m <;> cases raw x m 1 <;> decide

theorem sign (e : Loaded x q b) (m : Nat) :
    neighbor x m=(if q ^^ b then raw x m 0 else !raw x m 0) := by
  induction m with
  | zero =>
    rw [(start e).1,(start e).2.2]
    cases q <;> cases b <;> rfl
  | succ m ih =>
    rw [(low e m).2,(low e m).1,ih]
    split <;> rfl

theorem direction (e : Loaded x q b) (m : Nat) :
    pair x (m+1)=(pair x m+(if run x 2 5 then 1 else 3))%4 := by
  rw [pair,pair,(low e m).1,high e,sign e,e.physical.2.1]
  cases q ^^ b <;> cases raw x m 0 <;> cases raw x m 1 <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
