import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnOrbit

/-!
An intrinsic 0010 at the western boundary fires the same switch twice,
first on a one and then on a zero, at the same site two ticks later.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {u : Text} {d o t : Nat} {a : Int}

/-- Physical enclosure with its actual first and last sites. -/
def Envelope (x : Row) (l : Int) (v : Text) :=
  (∀i<l,x i=decide (i%2=0)) ∧ (∀i : Nat,x (l+↑i)=WriteChain.Strip.atBit v i) ∧
  WriteChain.Strip.normal v ∧ WriteChain.Strip.Final true v

def location (u : Text) (o n : Nat) : Int :=
  2*↑(WriteChain.Strip.place u n)+1-↑o

theorem enclosing (h : Ascent x u d o) (e : o%2=0) (t : Nat) :
    Envelope (Rule30.run x t) (location u o (d+t)) (WriteChain.Strip.evolve u (d+t)) := by
  have z := WriteChain.Strip.running u (d+t)
  refine ⟨?_,?_,h.root.1.always _,h.root.2.1.always _⟩
  · intro i l
    rw [h.same,z.1 _ (by unfold location at l;omega),WriteChain.Strip.stripe]
    simp
    omega
  intro i
  rw [h.same,location,
    show (2:Int)*↑(WriteChain.Strip.place u (d+t))+1-↑o+↑i+↑o=
      2*↑(WriteChain.Strip.place u (d+t))+1+↑i by omega,z.2]

theorem command (w : Envelope x (a-1) u) (e : a%2=0)
    (p : WriteChain.Strip.Pair u true false) : Junction x a true := by
  obtain ⟨l,v,_⟩ := w
  obtain ⟨⟨r,s⟩,y,z⟩ := p
  refine ⟨?_,?_,?_,?_⟩
  · intro i g
    by_cases b : i<a-1
    · exact l _ b
    rw [show i=a-1 by omega,show (a-1)%2=1 by omega]
    simpa using (v 0).trans r
  · exact Eq.trans (congrArg x (by omega : a=a-1+↑(1:Nat))) ((v 1).trans s)
  · exact Eq.trans (congrArg x (by omega : a+1=a-1+↑(2:Nat))) ((v 2).trans y)
  exact Eq.trans (congrArg x (by omega : a+2=a-1+↑(3:Nat))) ((v 3).trans z)

theorem repeated (e : a%2=0) (h : Junction x a true) :
    Junction (Rule30.step (Rule30.step x)) a false := by
  obtain ⟨q,l,v,_⟩ := repair e h
  refine ⟨l,v,?_,?_⟩
  · rw [Rule30.step,show a+1-1=a by omega,q.2.2.1,q.2.2.2]
    rfl
  rw [Rule30.step,show a+2-1=a+1 by omega,q.2.2.2,
    Rule30.step,Rule30.step,show a+2+1-1=a+2 by omega,
    show a+2-1=a+1 by omega,h.2.2.1,h.2.2.2]
  cases x (a+2+1) <;> cases x (a+2+1+1) <;> rfl

theorem double (g : Junction (Rule30.run x t) a true) (e : a%2=0) :
    Switch x t a true ∧ Switch x (t+2) a false := by
  have h : Junction (Rule30.run x (t+2)) a false := repeated e g
  exact ⟨⟨g,repair e g⟩,⟨h,repair e h⟩⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
