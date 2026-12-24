import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightPins

/-!
Backward synchronization over the same fixed period-65 background.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The fixed pure period underlying every western program. -/
def sea (n : Nat) := (0x1fa4b6a2bacc68301 : Nat).testBit (n%65)

def band (o : Int) : Row := fun i => sea ((o-6-i)%65).toNat

def Same (x y : Row) (a : Int) := ∀i≤a,x i=y i

def Edge (x : Row) (o : Int) (p : Nat → Bool) := ∀j : Nat,x (o-1-↑j)=p j

theorem physicalSea : ∀k : Fin 65,
    localRule (sea (k.val+1)) (sea k.val) (sea (k.val+64))=sea (k.val+8) := by
  decide +kernel

theorem seaEq {i j : Nat} (q : i%65=j%65) : sea i=sea j := by rw [sea,sea,q]

theorem moveBand (o : Int) : Rule30.step (band o)=band (o+8) := by
  funext i
  let j := ((o-6-i)%65).toNat
  have a : j<65 := by unfold j;omega
  rw [Rule30.step,band,band,band,band,
    seaEq (j:=j+1) (by unfold j;omega),
    seaEq (i:=((o-6-(i+1))%65).toNat) (j:=j+64) (by unfold j;omega),
    seaEq (i:=((o+8-6-i)%65).toNat) (j:=j+8) (by unfold j;omega)]
  exact physicalSea ⟨j,a⟩

theorem atBand (o : Int) (t : Nat) : Rule30.run (band o) t=band (o+8*↑t) := by
  induction t with
  | zero => simp [Rule30.run]
  | succ t ih =>
    rw [Rule30.run,ih,moveBand,show o+8*↑t+8=o+8*↑(t+1:Nat) by omega]

theorem backBand (o : Int) : Rule30.run (band o) 8=band (o-1) := by
  rw [atBand]
  funext i
  rw [band,band]
  apply seaEq
  omega

theorem onBand (o : Int) (j : Nat) (l : 5≤j) :
    band o (o-1-↑j)=west j := by
  rw [band,west,if_neg (by omega),sea,
    show ((o-6-(o-1-↑j))%65).toNat%65=(j-5)%65 by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
