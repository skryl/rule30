import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagRun

/-!
Begin at a fixed 28-tick preparation, before the long front train.
The patch is the finite prefix of the returning command bank. The
western stock is supplied independently of the computed dividend.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {f : Tape → Tape} {n B i : Nat}

def boot (f : Tape → Tape) (n : Nat) (u : Flow.Program) :=
  Rec.concat (steps (f (seed (u 0+1))) 28) n (film u 0)

def original (f : Tape → Tape) (n : Nat) (u : Flow.Program) :=
  Double.config (boot f n u) n

theorem west (f : Tape → Tape) (n : Nat) (u : Flow.Program) (z : Nat) :
    original f n u (407-↑z)=film u 0 z := by
  rw [original,Double.config,RingScan.row,if_neg (by omega),boot,Rec.concat,
    if_neg (by omega)]
  apply congrArg (film u 0);omega

theorem east (f : Tape → Tape) (n : Nat) (u : Flow.Program) (z : Int)
    (l : ↑(n+407 : Nat)<z) : original f n u z=false :=
  Double.Loaded.east _ _ _ l

theorem loaded (p : Supports f n B i 0) (u : Flow.Program) :
    steps (boot f n u) (15*B)=Flow.ready f n B 0 u := by
  let s := seed (u 0+1)
  have h : ∀q<n, boot f n u q=steps (f s) 28 q := fun _ l => if_pos l
  have e := through h (15*B)
  have v := Renew.prefixTrain (p s).ends.front (r:=B) (by omega)
  have t : At (steps (boot f n u) (15*B)) n (train pulse [] B) := by
    rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
    exact ((Profile.launch e _).trans
      (Profile.launch (x:=steps (steps (f s) 28) (15*B)) (y:=steps (steps (f s) 28) (15*B))
        (n:=n) (fun _ _ => rfl) (15*B)).symm).trans v
  have w := Flow.held (Flow.locks u 0) (show drop (boot f n u) n=film u 0 from Rec.tail _ _ _) t
  funext q
  rw [Flow.ready,Flow.page,Rec.concat]
  split
  · rename_i z
    rw [Flow.head,steps_add]
    exact e _ z
  rename_i z
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  rw [Nat.add_sub_cancel_left]
  exact congrFun w a

def delayed (x : Row) (B : Nat) : Row :=
  fun z => Rule30.run x (15*B) (↑(15*B : Nat)+z)

theorem later (x : Row) (B t : Nat) (z : Int) :
    Rule30.run (delayed x B) t z=Rule30.run x (15*B+t) (↑(15*B : Nat)+z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show ↑(15*B : Nat)+(z-1)=↑(15*B : Nat)+z-1 by omega,
      show ↑(15*B : Nat)+(z+1)=↑(15*B : Nat)+z+1 by omega]

theorem resumed (p : Supports f n B i 0) (u : Flow.Program) :
    delayed (original f n u) B=Flow.row f n B 0 u := by
  funext z
  rw [delayed,original,Double.translate,Flow.row,Double.config,RingScan.row]
  split
  · rename_i v
    have a := Cascade.ahead _ _ (RingScan.blank (boot f n u)) (15*B)
      (↑(n+407 : Nat)-z) (by omega)
    unfold Cascade.frame at a
    exact Eq.trans (congrArg (Rule30.run _ _) (by omega)) a
  rename_i v
  rw [←loaded p,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
