import Rule30.TrackSpoolHandoff

/-! Every emitting Y mark has a raw causal link to the corresponding
X mark, in order. The final active mark regenerates at the next gate.
The other links are recurrences on their own eastward rays. The link
theorems do not require a legal source tape. -/
namespace Rule30.TrackSpool.Depth
open Front DoubleRelay.Bobbin
set_option Elab.async false

def arrive (x : Row) (n : Nat) := run x (hold (boundary n true))

variable {x : Row} {n m i r : Nat} {z : Int} {b : Bool}

theorem elapsed (h : 0<n) :
    date (n*2) false=date n true+hold (boundary n true) := by
  rw [date,date,←(timing h).2,Front.tick]

theorem liveLink (g : poised x z (boundary n true) b) (l : i<n) (s : r<4) :
    arrive x n (bright z (n*2) false (2*i+r/2) (r%2))=
      x (bright z n true i (r+1)) := by
  have h : 0<n := by omega
  have p := forward g
  rw [bright,bright,routed l s,←(timing h).2]
  split
  · rename_i e
    have a : i=n-1 := by omega
    have c : r+1=4 := by omega
    have v := g.2.value
    rw [Pulse.atSite,show edge z (boundary n true)+ -2=site z (boundary n true) (boundary n true)
      by rw [latest];omega] at v
    rw [c,a,newestY h,arrive,(contact p.2).1,v]
  have k := kept g.1 (brightFits (y:=true) l (show r+1<5 by omega)) 0 (by decide)
  simpa only [Int.add_zero,arrive] using k

theorem coldLink (g : poised x z (boundary n true) b) (l : i<n) :
    arrive x n (dark z (n*2) false i)=x (dark z n true (2*i+1)) := by
  rw [dark,dark,coldRoute,←(timing (show 0<n by omega)).2]
  exact kept g.1 (darkFits (show 2*i+1<2*n by omega)) _ (by decide)

theorem rewind (g : poised x z (boundary n true) b) (h : 0<n) :
    poised (arrive x n) z (boundary (n*2) false) b := by
  rw [←(timing h).2]
  have a := forward g
  exact ⟨a.1,a.2.toContact⟩

theorem renewed (g : poised x z (boundary n true) b) (h : 0<n) (l : m≤n)
    (v : Shows x z n (m*2) true b) :
    Shows (arrive x n) z (n*2) m false b := by
  have u := (rewind g h).1
  constructor
  · rw [phaseAt,u _ (by omega),Pulse.base,decide_eq_true (by omega)]
  · intro i _ k _
    rw [zero,u _ (by omega),Pulse.base,decide_eq_false]
    omega
  · intro i a r c
    have e : r<2 := c
    have d := liveLink g (show i/2<n by omega) (show 2*(i%2)+r<4 by omega)
    rw [show 2*(i/2)+(2*(i%2)+r)/2=i by omega,show (2*(i%2)+r)%2=r by omega] at d
    rw [d]
    exact v.active _ (by omega) _ (show 2*(i%2)+r+1<5 by omega)
  intro i a
  rw [coldLink g (show i<n by omega)]
  exact v.cold _ (by omega)

theorem letterPass (n m : Nat) (b : Bool) :
    Code.pass (⟨Weave.slot true,Lanes.text true true (if b then letters n else Choice.zeros (m*2))⟩ :
      Window.Config)=
      (⟨Weave.slot true,Lanes.text true false (if b then letters (n*2) else Choice.zeros m)⟩ :
        Window.Config) := by
  let w := if b then letters n else Choice.zeros (m*2)
  change Code.pass (Weave.pivot table true (w.flatMap (table.write true)))=_
  rw [Weave.second]
  change Weave.start table (Weave.turn machine.compile (true,w))=_
  rw [Weave.Machine.exactly]
  have p : machine.turn (true,w)=(true,if b then letters (n*2) else Choice.zeros m) := by
    unfold w
    cases b
    · exact repeatZero _
    exact active _
  rw [p];rfl

theorem causal (g : poised x z (boundary n false) b) (h : 0<n) (l : m≤n) (a : Bool) :
    let mid := send x z n a
    let child := arrive mid n
    poised child z (boundary (n*2) false) a ∧
    Shows child z (n*2) m false a ∧
    projected child z (n*2) m false=Code.pass (projected mid z n (m*2) true) := by
  have p := deliver g h (show m*2≤2*n by omega) a
  have r := renewed p.1 h l p.2
  exact ⟨rewind p.1 h,r,by rw [projection r,projection p.2,letterPass]⟩

end Rule30.TrackSpool.Depth
