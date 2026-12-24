import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixCycle

/-!
One hardwired output and schedule implement a joint binary operation beyond the loaded prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Output (x : Row) (o : Int) (T n N r : Nat) (c : Bool) :=
  let M := 2048*period n
  ∃d,Which d ∧ ∃i<n,∃a b,Write.Opposite b a n i ∧
    ∃s,M≤s ∧ s<M+M ∧ ∃p q g : Bool,∀u v : Bool,∀k : Nat,
      bit x o T n N r c d (s+M*k) (if v ^^ q then b else a) (u ^^ p)=(g ^^ (u && v))

variable {x : Row} {o : Int} {T n N : Nat}

theorem output (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (c : Bool) :
    Output x o T n N r c := by
  obtain ⟨d,u,i,v,a,b,e,w⟩ := edge h l q r c
  let M := 2048*period n
  have m : 0<M := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨t,y,z⟩ := w M
  let F := fun j k : Bool => bit x o T n N r c d t (if k then b else a) j
  obtain ⟨p,q',g,f⟩ := Write.Face.shape F z
  have j := Nat.mod_lt (t-M) m
  refine ⟨d,u,i,v,a,b,e,M+(t-M)%M,?_,?_,p,q',g,?_⟩
  · exact Nat.le_add_right _ _
  · exact Nat.add_lt_add_left j _
  intro A B k
  exact (reduce (cycle h l u r c (if B ^^ q' then b else a) (A ^^ p)) y k).trans (f A B)

theorem compiled (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (c : Bool) :
    (∀w b,Installed (input x o T n N r w b c) x o T n N r w 1 (rear b)) ∧
      Output x o T n N r c :=
  ⟨fun w b => installed h l (fits b l) (cost b) n r w c,output h l q r c⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
