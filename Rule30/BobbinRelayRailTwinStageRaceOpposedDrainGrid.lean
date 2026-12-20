import Rule30.BobbinRelayRailTwinStageRaceOpposedDrainRead

/-!
An independently chosen square of operands initializes the loop.
The inverse phase, first scheduled date and subsequent times are
identical across each square. The western stock is the same literal
268-bit periodic word for every square, starting at site zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Loop



def tape (N i j : Nat) := Rec.concat
  (passes (east false false (Keep.Grid.first N i j)) (15*Keep.Grid.phase N)) (Keep.Grid.west N i j) base
def config (N i j : Nat) := shift (row (tape N i j)) (Keep.Grid.west N i j)

variable {N i j r k : Nat}

theorem independent (N i j r : Nat) :
    config N i j (-↑r)=bits.testBit (r%268) := by
  rw [config,shift,RingScan.row,if_neg (by omega),
    show (-(-↑r-↑(Keep.Grid.west N i j):Int)).toNat=Keep.Grid.west N i j+r by omega]
  have e : drop (tape N i j) (Keep.Grid.west N i j)=base := Rec.tail _ _ _
  exact congrFun e r

theorem load (u : i≤N) (v : j≤N) :
    Loaded (tape N i j) (Keep.Grid.west N i j) (Keep.Grid.front N i) (Keep.Grid.back j) false ∧
    drop (tape N i j) (Keep.Grid.west N i j)=base := by
  have h := Keep.Grid.square u v base
  have e : ∀r<Keep.Grid.west N i j,steps (Keep.Grid.tape N i j base) 2 r=tape N i j r := by
    have f : ∀r<Keep.Grid.west N i j, Keep.Grid.tape N i j base r=
        passes (east false false (Keep.Grid.first N i j)) (15*Keep.Grid.phase N+2) r :=
      fun _ l => if_pos l
    intro r l
    rw [through f 2 _ l,passes_add,cancel,tape,Rec.concat,if_pos l]
  exact ⟨init (transport (Keep.Grid.positive N i j) e h),Rec.tail _ _ _⟩

theorem iterate (u : i≤N) (v : j≤N) (l : r≤Keep.Grid.back j) :
    Loaded (passes (tape N i j) (45*r)) (Keep.Grid.west N i j+268*r)
      (Keep.Grid.front N i+15*r) (Keep.Grid.back j-r) false ∧
    drop (passes (tape N i j) (45*r)) (Keep.Grid.west N i j+268*r)=base := by
  have b := run (Keep.Grid.positive N i j) (load u v).1 (load u v).2 l
  simpa only [Bool.and_false] using b

def probe (N i j r t : Nat) :=
  Rule30.run (config N i j) t (↑t+1-268*↑r)

theorem read (N i j r t : Nat) :
    probe N i j r t=atTime (tape N i j) t (Turn.last (Keep.Grid.first N i j) (Keep.Grid.second N i j)+268*r) := by
  rw [probe,config,shifted]
  simp only [atTime,Cascade.frame,Int.zero_add]
  congr 1
  unfold Keep.Grid.west cut
  omega

theorem enough (u : i≤N) (v : j≤N) :
    Turn.last (Keep.Grid.first N i j) (Keep.Grid.second N i j)+2≤Keep.Grid.horizon N := by
  unfold Turn.last Keep.Grid.first Keep.Grid.second Stage.ray Keep.Grid.horizon
  omega

theorem alarm (u : i≤N) (v : j≤N) (l : r≤Keep.Grid.back j) :
    let t := stamp (Keep.Grid.horizon N) r
    probe N i j r (t-1)=true ∧ probe N i j r t=(r==Keep.Grid.back j) ∧
    Rule30.run (config N i j) t (↑t-268*↑r)=(r != Keep.Grid.back j) := by
  obtain ⟨a,b,c⟩ := pulseBit (Keep.Grid.positive N i j) (load u v).1 (load u v).2 l (enough u v)
  dsimp only
  rw [read,read,config,shifted]
  refine ⟨a,b,?_⟩
  rw [show (↑(stamp (Keep.Grid.horizon N) r):Int)-268*↑r-↑(Keep.Grid.west N i j)=
      ↑(stamp (Keep.Grid.horizon N) r)-↑(Turn.last (Keep.Grid.first N i j) (Keep.Grid.second N i j)+268*r+1)
      by unfold Keep.Grid.west cut;omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using c

theorem count (u : i≤N) (v : j≤N) (l : r≤Keep.Grid.back j)
    (t : k≤Keep.Grid.front N i+15*r) :
    probe N i j r (clock (Keep.Grid.horizon N) r+15*k)=(k != Keep.Grid.front N i+15*r) := by
  rw [read]
  exact forward (Keep.Grid.positive N i j) (load u v).1 (load u v).2 l (enough u v) t

end Loop
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
