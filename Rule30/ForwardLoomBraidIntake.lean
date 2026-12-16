import Rule30.ForwardLoomBraidShield

/-! A single installation west of the program, for all sixteen truth
tables. An arbitrary infinite extension past site 119 is permitted. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Watched.Control

def launchPlan : Rejoin.Plan := List.replicate 6 (true,false)
def mask := 0x61e37e3ea20d0363c5
def side := 0x80801001042201000
def routePlan : Rejoin.Plan :=
  List.ofFn fun i : Fin 71 => (mask.testBit i.val,side.testBit i.val)

def program (f : Key) : Nat :=
  [213333746509740019986862152002539,21205043318095473225156731340779,
   33639494590787364729090839849963,521072607602913909657795082234859,
   116925703178367670129170612750315,204884489051913321970283296065515,
   38641995284326372052866478025707,102448561773098080945195418650603,
   102120095051019432713911449421803,29859646677800862518531500977131,
   90321618030875632801550827432939,15548863726803369568321420569579,
   20680125189641270807778290478059,93455525249130563718410555796459,
   367697380844473748900974522271723,213984791503657655874122459908075][f.val]!

def start (f : Key) (a b : Bool) := program f ||| ((State.word ⟨a,true,false,b⟩) <<< 110)
def panel (d : Bool) := if d then 347356459897290365063619899260422 else
  22837906238863638280463878684166
def arrived (d : Bool) := Rejoin.sweep routePlan (panel d)

theorem launchSize : launchPlan.length=6 := rfl
theorem routeSize : routePlan.length=71 := List.length_ofFn

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

theorem programs : ∀f : Key,program f >>> 88=(gate f false).bits ∧ program f<2^110 := by
  decide +kernel

theorem inputs : ∀f : Key,∀a b : Bool,
    start f a b%2^110=program f ∧ start f a b >>> 110=State.word ⟨a,true,false,b⟩ := by
  decide +kernel

theorem startOK : ∀f : Key,∀a b : Bool,
    Rejoin.fits launchPlan (start f a b)=true ∧ 109≤reach launchPlan (start f a b) 119 ∧
    (Rejoin.sweep launchPlan (start f a b))%2^109=panel (evaluate f a b) := by
  decide +kernel

theorem edit : ∀d : Bool, Recall.toggle (panel d) 108=panel (!d) ∧ (panel d).testBit 108=d := by
  decide +kernel

theorem routeOK : ∀d : Bool,
    Rejoin.fits routePlan (panel d)=true ∧ 40≤reach routePlan (panel d) 109 ∧
    Holds (arrived d) (!(!d)) := by
  unfold Holds inside
  decide +kernel

end Rule30.ForwardLoom.Braid.Intake
