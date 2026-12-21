import Rule30.TrackSpoolSpindlePortalSource

/-!
The emitted cell crosses the generated carry gap and reaches
a live rank of the same register, even at the terminal strobe.
No continuation of the source train is assumed after release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

variable {s k r j m d : Nat} {a : Bool} {v : List Op}

def Fits (v : List Op) (j : Nat) := -↑(4*budget v:Nat)≤q.tap j

theorem space (e : Board.count v a=32*k) (u : 2^j≤15*k) : Fits v j := by
  have g := fit (s:=0) (a:=a) (v:=v) (j:=j) (by
    rw [e,(aligned k).2];unfold visit;omega)
  exact Int.le_trans g (Int.le_of_lt (q.decreasing (by omega)))

theorem routed (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (u : Fits v j) (w : value r s=2^j*m) :
    let y := stage v a r s
    Signal.Ready y ∧ Signal.emitted y=decide (s=15*k) ∧
    lo j y=decide (m%2=1) ∧ ∀z,q.tap j<z → z< -2 → y z=false := by
  have p := stateAt h r e l
  have g := negative j
  have c := (q.blank j (q.stream (value r s))).mp
    ((q.reset _ j).mpr (show 2^j ∣ value r s from ⟨m,w⟩))
  refine ⟨⟨(p _ (by unfold budget;omega) (by decide)).trans (two _).2,
    (p _ (by unfold budget;omega) (by decide)).trans (two _).1⟩,?_,?_,?_⟩
  · rw [Signal.emitted,later];exact (release h r e l).1
  · rw [lo,p _ u (by omega),w,q.active]
  intro z z₁ z₂
  exact (p z (by unfold Fits at u;omega) (by omega)).trans (c.2 z z₁ (by omega))

theorem odd (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (u : Fits v j) (w : value r s=2^j*m)
    (p : q.tap j=Signal.head (d+1)) :
    let y := stage v a r s
    let z := localAt v a r (visit s+(d+2)) (q.tap j)
    lo j y=decide (m%2=1) ∧
    z=(lo j y ^^ (decide (s=15*k) ^^ decide ((d+1)%2=1))) ∧
    Signal.trial y (d+1) (q.tap j)=(!z) := by
  obtain ⟨b,t,g,c⟩ := routed h e l u w
  have h₁ : HeadContact.Clear (stage v a r s) (-2) (2*d+1) :=
    fun z lo hi=>c z (by rw [p];unfold Signal.head;omega) hi
  dsimp only
  refine ⟨g,?_,?_⟩
  · rw [←later,lo,p,Signal.odd b h₁,Signal.through,t]
  rw [←later,p,Signal.effectOdd b h₁]

theorem even (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (u : Fits v j) (w : value r s=2^j*m)
    (p : q.tap j=Signal.side d) (d₀ : 0<d) :
    let y := stage v a r s
    let z := localAt v a r (visit s+(d+2)) (q.tap j-1)
    lo j y=decide (m%2=1) ∧
    localAt v a r (visit s+(d+1)) (q.tap j)=lo j y ∧
    z=(localAt v a r (visit s+(d+1)) (q.tap j-1) ^^
       (lo j y || (decide (s=15*k) ^^ decide (d%2=1)))) ∧
    Signal.trial y (d+1) (q.tap j-1)=(z ^^ (!lo j y)) := by
  obtain ⟨b,t,g,c⟩ := routed h e l u w
  have h₁ : HeadContact.Clear (stage v a r s) (-2) (2*d) :=
    fun z lo hi=>c z (by rw [p];unfold Signal.side Signal.head;omega) hi
  have f : q.tap j-1=Signal.head (d+1) := by rw [p];unfold Signal.side Signal.head;omega
  dsimp only
  refine ⟨g,?_,?_,?_⟩
  · rw [←later,lo,p,Signal.stored b h₁ d₀]
  · rw [←later,←later,f,lo,p,Signal.even b h₁ d₀,Signal.through,t]
  rw [←later,f,lo,p,Signal.effectEven b h₁ d₀]

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
