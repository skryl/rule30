import Rule30.WatchHeadCanalWall
import Rule30.CompassQueueFlareCoastLine

/-! The Canal wall as a moving plate. The bit convention here follows
increasing spatial coordinate, reversing the original column index. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

def bits : Nat := 0x1e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719ca1c121cd73d931f93a8e27ed07e569bc12c41e97431f371178b2d0e8dd86cf2c96a26538
def bit (i : Int) := bits.testBit (i%533).toNat

theorem same {i j : Int} (h : i%533=j%533) : bit i=bit j := by
  rw [bit,bit,h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem agreement : ∀ j : Fin 533, bit (-↑j.val)=ground 0 j.val := by decide +kernel

theorem wall (d : Nat) : bit (-↑d)=ground 0 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases l : d<533
    · exact agreement ⟨d,l⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [Nat.add_comm,ground,field,periodic]
    rw [same (i:=-↑(k+533:Nat)) (j:=-↑k) (by omega)]
    exact ih k (by omega)


theorem fieldAt (t d : Nat) : bit (-↑d-41*↑t)=ground t d := by
  induction t generalizing d with
  | zero => simpa using wall d
  | succ t ih =>
    rw [show -↑d-41*↑(t+1:Nat) = -↑(d+41:Nat)-41*↑t by omega,ih,ground,skew]
    rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem tick (i : Int) :
    localRule (bit (i-1)) (bit i) (bit (i+1))=bit (i+(-40)-1) := by
  have f : ∀ j : Fin 533, localRule (bit (↑j.val-1)) (bit j.val)
      (bit (↑j.val+1))=bit (↑j.val+(-40)-1) := by decide +kernel
  let j : Fin 533 := ⟨(i%533).toNat,by omega⟩
  have h : ↑j.val=i%533 := by dsimp [j];omega
  rw [same (i:=i-1) (j:=↑j.val-1) (by omega),
    same (i:=i) (j:=↑j.val) (by omega),
    same (i:=i+1) (j:=↑j.val+1) (by omega),
    same (i:=i+(-40)-1) (j:=↑j.val+(-40)-1) (by omega)]
  exact f j


def plate : Plate where
  read := bit
  period := 533
  east := 1
  drift := -40
  phase a := (a%533).toNat
  past i := (i+40)%533
  future i := (i+493)%533
  inRange a := by omega
  left a := same (by omega)
  centre a := same (by omega)
  right a := same (by omega)
  back a := by omega
  advance a := by omega
  rule := tick

abbrev Track := Line plate

theorem permitted {x : Row} {r p : Int} {A D t : Nat}
    (a : Track x r p A D) (l : A≤t) (u : t+1≤D) :
    possible plate ((p-40*↑t)%533).toNat (word (frame x t) r 2)=true := by
  cases e : possible plate ((p-40*↑t)%533).toNat (word (frame x t) r 2)
  · exact False.elim (guard e x r p A D t a l u (by
      change ((p+ -40*↑t)%533).toNat=_
      omega) rfl)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
