import Rule30.GridRevisitClockRailCapEnd
import Rule30.Locality

/-!
Cut a rail at the end of a fixed-length receiver. Early reports on
the uncut rail survive. If only the idle clock reaches the closing
patch then the fixed detector remains silent for all time.
-/
namespace Rule30.Grid.Revisit.ClockRail.Cap
open HiddenTile (Strip tick)
open Plan.Packed (ones ones_bit)
open HiddenTile.Restart (Past Bar)
open Wide (rings)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 1500
open HiddenTile.Restart (under realized)
open Ruler (frame)

def target (i : Int) := if i< -1160 then decide (i%2=0) else stamp.testBit (i+1160).toNat
def drive (p t : Nat) := (idle (p+t) 711).toNat+2*(idle (p+t) 710).toNat
def close (y : Row) (p r : Nat) : Row := fun i =>
  if i< -231-↑r then under (drive p) (-231) r target i else y i
def Pulse (x : Row) := ∃t,rings (run x t)

structure Idle (y : Row) (p r : Nat) : Prop where
  aligned : (p+r)%15=8
  exact : ∀t,t≤r → ∀i : Int,-231-↑r+↑t≤i → i≤232 →
    run y t i=idle (p+t) ((-233-↑r+↑t-i)%713).toNat

variable {y : Row} {p r t : Nat} {i : Int}

theorem past (p r : Nat) (y : Row) : Past (close y p r) (-927-4*↑r) := by
  have a : Past target (-927) := by
    intro i h
    rw [target]
    split
    · rfl
    rw [west ⟨(i+1160).toNat,by omega⟩]
    simp only [show (i+1160).toNat%2=0 ↔ i%2=0 by omega]
  intro i h
  rw [close,if_pos (by omega)]
  exact a.underneath (j:= -231) (by decide) (drive p) r _ h

theorem front (p : Nat) (l : -231-↑r+↑t≤i) : run (close y p r) t i=run y t i := by
  apply light_cone
  intro k a _
  rw [close,if_neg (by omega)]

theorem pass (p : Nat) (h : rings (run y t)) (l : t+542≤r) : Pulse (close y p r) :=
  ⟨t,Wide.localize (fun _ a _ => (front p (by omega)).symm) h⟩

theorem Idle.clock (h : Idle y p r) (t : Nat) (l : t<r) :
    Strip (frame (close y p r) t) (-231-↑r) 2 (drive p t) := by
  intro j u
  rw [frame,front p (by omega),h.exact _ (by omega) _ (by omega) (by omega),drive,
    show ((-233-↑r+↑t-(-231-↑r+↑j+↑t):Int)%713).toNat=711-j by omega]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem Idle.back (h : Idle y p r) (i : Int) (a : i< -231) :
    run (close y p r) r i=target i := by
  have z := realized (t:=0) (j:= -231) (d:=r) (x:=close y p r) (c:=drive p) (y:=target)
    (fun k l => if_pos l) (fun k l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
      exact h.clock k l) i a
  rwa [Nat.zero_add] at z

theorem Idle.endWord (h : Idle y p r) : Strip (run (close y p r) r) (-1160) 1393 stamp := by
  intro u l
  by_cases a : u<929
  · rw [h.back _ (by omega),target,if_neg (by omega),
      show (-1160+↑u+1160:Int).toNat=u by omega]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 929≤u by omega)
  rw [front p (by omega),h.exact _ (by omega) _ (by omega) (by omega),
    east ⟨v,by omega⟩,idle,idle,←phase (p+r),h.aligned,
    show ((-233-↑r+↑r-(-1160+↑(929+v:Nat)):Int)%713).toNat=711-v by omega]

theorem Idle.west (h : Idle y p r) : Past (run (close y p r) r) (-927) := by
  intro i l
  rw [h.back _ (by omega),target]
  split
  · rfl
  rw [Cap.west ⟨(i+1160).toNat,by omega⟩]
  simp only [show (i+1160).toNat%2=0 ↔ i%2=0 by omega]

theorem Idle.silent (h : Idle y p r) : ¬Pulse (close y p r) := by
  rintro ⟨t,z⟩
  by_cases l : t<r
  · obtain ⟨q,a,w⟩ := z
    apply cold (t:=p+t) (r:=((-233-↑r+↑t+↑q:Int)%713).toNat)
    intro i u
    have g := w i (by omega)
    rw [front _ (by omega),h.exact _ (by omega) _ (by omega) (by omega),idle,
      show ((-233-↑r+↑t-(-↑q-↑i):Int)%713).toNat%713=
        (((-233-↑r+↑t+↑q:Int)%713).toNat+i)%713 by omega] at g
    exact g
  rw [show t=r+(t-r) by omega,run_add] at z
  exact finished h.endWord h.west _ z

end Rule30.Grid.Revisit.ClockRail.Cap
