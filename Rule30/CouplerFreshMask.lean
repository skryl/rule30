import Rule30.CouplerFresh
import Rule30.MovingReelMarchRay
import Rule30.MarchMaskRound

/-! The ordinary masked Duo result supplies the raw input.
The other operand is one physical bit of a twenty-cell pad. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v h : Bool}

def scan (c d v : Bool) : Ray.Scan := ⟨6,20,pad c d,Mask.relay v false false⟩

def into (c d v : Bool) (p : Row) :=
  route (Duo.gate fun x _=>x)
    (route (Mask.stage v) (Ray.line (scan c d v) (route (passes 3) p)))

def install (q : Duo.Instruction) (c d v : Bool) (p : Row) := Duo.install q (into c d v p)

def arrival (x : Row) (q : Duo.Instruction) := view (run x (622+52*q.delay)) (-303-26*↑q.delay)

def output (x : Row) (q : Duo.Instruction) := view (run x (700+52*q.delay)) (-342-26*↑q.delay)

theorem raw (c d v a b : Bool) :
    Ray.valid (scan c d v) (Mask.record v a b) (token c d (a ^^ v))=true := by
  cases c <;> cases d <;> cases v <;> cases a <;> cases b <;> decide +kernel

theorem handover (w : West x (into c d v p)) (g : Has x (live b a)) :
    West (Toggle.strip x) (Ray.line (scan c d v) (route (passes 3) p)) ∧
      Has (Toggle.strip x) (Mask.record v a b) := by
  have q := Duo.active (p:=route (Mask.stage v) (Ray.line (scan c d v) (route (passes 3) p)))
    (f:=fun x _=>x) w g
  have y := Mask.arrange v a b q.2.2.1 q.2.2.2
  rw [Echo.compose,show 5+(Mask.stage v).length=8 from rfl] at y
  exact y

variable {q : Duo.Instruction}

theorem joined (x : Row) (q : Duo.Instruction) (c d v : Bool) :
    Ray.after (Toggle.strip (Duo.next x q)) (scan c d v)=arrival x q := by
  funext j
  simp only [Ray.after,Toggle.strip,station,Duo.next,arrival,view_run,view,←run_add,scan]
  rw [show Duo.time q+(26*8+6)=622+52*q.delay by unfold Duo.time;omega]
  congr 1
  unfold position Duo.distance
  omega

theorem handed (w : West x (install q c d v p)) (g : Has x (live a b)) :
    West (arrival x q) (route (passes 3) p) ∧
    Has (arrival x q) (token c d (q.op a b ^^ v)) := by
  have z := Duo.round (u:=q) (p:=into c d v p) w g
  have t := handover z.1 z.2
  rw [←joined x q c d v]
  exact Ray.cross (raw c d v _ _) t.1 t.2

theorem cells (w : West x (install q c d v p)) (g : Has x (live a b)) :
    run x (622+52*q.delay) (-283-26*↑q.delay)=(q.op a b ^^ v) ∧
    run x (622+52*q.delay) (-303-26*↑q.delay+pin c)=d := by
  have h := (handed w g).2
  have r := high h
  rw [arrival,view,show -303-26*(q.delay:Int)+20= -283-26*↑q.delay by omega] at r
  exact ⟨r,low h⟩

theorem finish (x : Row) (q : Duo.Instruction) : station (arrival x q) 3=output x q := by
  funext j
  simp only [station,arrival,output,view_run,view,←run_add]
  rw [show 622+52*q.delay+26*3=700+52*q.delay by omega]
  congr 1
  unfold position
  omega

theorem round (w : West x (install q c d v p)) (g : Has x (live a b)) :
    West (output x q) p ∧ Has (output x q)
      (live (first c d (q.op a b ^^ v)) (second c d)) := by
  have h := handed w g
  rw [←finish]
  exact next h.2 h.1

theorem diagnostic (w : West x (install q c d v p)) (g : Has x (live a b)) (e : Bool) :
    let z := station (edit (arrival x q) 20 e) 3
    West z p ∧ Has z (live (first c d e) (second c d)) := by
  have h := handed w g
  exact influence h.2 h.1 e

end Rule30.Coupler.Fresh
