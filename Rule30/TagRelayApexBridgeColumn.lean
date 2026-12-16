import Rule30.TagRelayApexBridgeCompile
import Rule30.TagRelayApexEcho

/-! A common sensor column for arbitrary receivers through the first n ticks after arrival at the rail, followed by the full Cross landing. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open Fir (view)
open Ruler (frame)
open HiddenTile.Holly.Home.Four (Store carry)
open Sixteen.Switch (Program Op Table)
set_option maxHeartbeats 1200000
variable {x v y : Row} {i a : Nibble} {t n k : Nat} {j : Int}

/-- The protected side includes both cells of the rail guard. The installed
receiver may have arbitrary width, output alphabet and running time. -/
theorem Corridor.protectedSide (g : Corridor x n i) (h : Corridor v n a)
    (same : ∀r,r<plan.rail n → x r=v r) (l : t≤plan.date n) :
    ∀r,r<plan.rail n → frame x t r=frame v t r := by
  induction t with
  | zero =>
    intro r b
    rw [Ruler.origin,Ruler.origin,same r b]
  | succ t ih =>
    intro r b
    by_cases e : plan.rail n-2≤r
    · rw [g.sent.fence l e b,h.sent.fence l e b]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      ih (by omega) _ (by omega),ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

namespace Bridge

theorem through {r : Receiver} (g : Ready x (route r n y) i)
    (h : Ready v (route r n y) a) (b : 148≤n) (l : t≤2162+11*n) (d : t≠2115) :
    run x t sensor=run v t sensor := by
  by_cases c : t<662
  · apply light_cone
    intro u _ p
    unfold sensor at p
    rw [g.base _ (by omega),h.base _ (by omega)]
  have eq : ∀j,j<plan.rail n → start x j=start v j := by
    intro j u
    change j< -1736-9*(n:Int) at u
    rw [(launch (y:=r.arm plan west n y) g).1 _ (by omega),
        (launch (y:=r.arm plan west n y) h).1 _ (by omega)]
  have S {k : Nat} := (routed g b).protectedSide (t:=k) (routed h b) eq
  have A : plan.date n=1500+10*n := rfl
  have B : plan.rail n= -1736-9*↑n := rfl
  suffices run (start x) (t-662) (-239)=run (start v) (t-662) (-239) by
    rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 662+(t-662)=t by omega] at this
    exact this
  by_cases f : plan.rail n-2≤ -239-↑(t-662:Nat)
  · rw [(routed g b).hears f (by omega),(routed h b).hears f (by omega),
      if_neg (by omega),if_neg (by omega)]
  by_cases p : t-662≤plan.date n
  · have z := S p (-239-↑(t-662:Nat)) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at z
  rw [show t-662=plan.date n+(t-662-plan.date n) by omega,run_add,run_add (start v)]
  apply light_cone
  intro j _ u
  have z := S (Nat.le_refl _) (j-↑(plan.date n)) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at z

theorem cross (g : Ready x (Cross.issue n y) i) (h : Ready v (Cross.issue n y) a)
    (b : 1249≤n) (l : t≤3581+10*n) (d : t≠2115) : run x t sensor=run v t sensor := by
  by_cases p : t≤3411+10*n
  · exact through (r:=Cross.reader) (y:=Cross.supply y) (n:=n) g h (by omega) (by omega) d
  rw [show t=3411+10*n+(t-(3411+10*n)) by omega,run_add,run_add v]
  apply light_cone
  intro j _ u
  unfold sensor at u
  have z := ((Cross.message_at g (by omega)).1 (j-(↑n-1150)) (by omega)).trans
    ((Cross.message_at h (by omega)).1 (j-(↑n-1150)) (by omega)).symm
  rwa [view,view,show (n:Int)-1150+(j-(↑n-1150))=j by omega] at z

end Bridge


end Rule30.TagRelay.Apex
