import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceOdd

/-!
A common phase gives both AND and NAND writes for each pair below the chosen target, with all other lower register coordinates held fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A full three-input table. Input polarities p and q and control
polarity c remain fixed throughout all eight visits. -/
def Family (x : Row) (o : Int) (T n t i j : Nat) :=
  ∃w p q c,∀a b z : Bool, ∃k<2^(n+1),
    Panel (Table x o T t k) w n i j (a ^^ p) (b ^^ q) ∧
    Gate x o (address x o T n) (t+4*k) (c ^^ (a && b)) (c ^^ z) ∧
    rail x o (t+4*k+1) (address x o T n)=((a && b) ^^ z)

variable {n i j : Nat} {x : Row} {o : Int} {T t : Nat}

theorem transfer {u v w : Tape} {a b : Bool}
    (h : Panel u w n i j a b) (l : i<n) (m : j<n) (e : ∀r<n,v r=u r) :
    Panel v w n i j a b :=
  ⟨(e i l).trans h.1,(e j m).trans h.2.1,
    fun r g a b => (e r g).trans (h.2.2 r g a b)⟩

theorem gates (h : Drifted x o T) (l : since x o T (n+1)≤t)
    (a : i<n) (b : j<n)
    (w : Surface (Table x o T t) (line x o T n t) n i j) :
    Family x o T n t i j := by
  obtain ⟨u,p,q,c,r⟩ := w
  refine ⟨u,p,q,c,?_⟩
  intro y z d
  obtain ⟨k,g,v,m⟩ := r y z
  obtain ⟨s,e,f,o'⟩ := place h (ready l n (by omega)) k g (c ^^ d)
  rw [m] at o'
  refine ⟨s,e,transfer v a b f,o',?_⟩
  rw [o'.2.2.2]
  cases c <;> cases y <;> cases z <;> cases d <;> rfl

theorem shared (h : Drifted x o T) (l : since x o T (n+1)≤t) :
    ∃s<4,∀i<n,∀j<n,i≠j → Family x o T n (t+s) i j := by
  obtain ⟨s,u,e,_⟩ := physical h l
  have k : since x o T (n+1)≤t+s := by omega
  refine ⟨s,u,?_⟩
  intro i a j b y
  apply gates h k a b
  rw [since] at k
  exact restriction h (by omega) e a b y

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
