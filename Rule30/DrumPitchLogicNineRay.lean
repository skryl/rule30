import Rule30.PacketSpatialEncode

/-! Finite eastern data can supply an arbitrary finite stream of
raw highs. At slot j the sample (564j, 570j−1) lies on the exact
left-moving light ray to (2106j, −972j−1). Its leftmost ancestor is
6j−1. For j positive this lies beyond the two registers. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix.Ray
open Diagonal.Packets
set_option Elab.async false
set_option maxHeartbeats 2000000

def edge (j : Nat) : Int := 6*(j:Int)-1
def read (x : Row) (j : Nat) := Ground.right x (564*j) (edge j)

theorem sample (x : Row) (j : Nat) :
    read x j=run x (564*j) (570*(j:Int)-1) := by
  rw [read,Ground.right,edge]
  congr 1 <;> omega

theorem distance (j : Nat) :
    (570*(j:Int)-1)-(-972*(j:Int)-1)=↑(2106*j-564*j:Nat) := by omega

theorem agree {x y : Row} (j : Nat) (e : ∀i,edge j≤i → x i=y i) : read x j=read y j :=
  Spatial.cone (fun _ _ => e _ (by omega))

def force (x : Row) (j : Nat) (a : Bool) : Row := fun i =>
  if i=edge j then xor (x i) (xor (read x j) a) else x i

theorem pin (x : Row) (j : Nat) (a : Bool) : read (force x j a) j=a := by
  by_cases h : read x j=a
  · have b : force x j a=x := by
      funext i
      simp [force,h]
    rw [b,h]
  apply Classical.byContradiction
  intro d
  have e : read (force x j a) j=read x j := by
    cases s : read x j <;> cases v : read (force x j a) j <;>
      cases a <;> simp_all
  have z : force x j a (edge j)=x (edge j) :=
    Spatial.cancel (fun l hl _ => by rw [force,if_neg (by omega)]) e
  rw [force,if_pos rfl] at z
  cases s : read x j <;> cases t : x (edge j) <;> cases a <;> simp_all

def write (x : Row) (v : Nat → Bool) (j : Nat) : Nat → Row
  | 0 => x
  | n+1 => force (write x v (j+1) n) j (v j)

theorem outside (x : Row) (v : Nat → Bool) (j n : Nat) (i : Int)
    (l : i<edge j ∨ edge (j+n)≤i) : write x v j n i=x i := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [write,force,if_neg (by unfold edge at *;omega)]
    exact ih _ (by unfold edge at *;omega)

theorem silence (x : Row) (j : Nat) (h : ∀i,edge j≤i → x i=false) : read x j=false := by
  have z (t : Nat) : run (fun _ => false) t=fun _ => false := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rw [agree (y:=fun _ => false) j h,read,Ground.right,z]

theorem inputs (x : Row) (v : Nat → Bool) (j n k : Nat) (l : j≤k)
    (b : ∀i,edge (j+n)≤i → x i=false) (d : ∀i,j+n≤i → v i=false) :
    read (write x v j n) k=v k := by
  induction n generalizing j with
  | zero =>
    rw [write,d _ (by omega)]
    exact silence _ k (fun i a => b i (by unfold edge at *;omega))
  | succ n ih =>
    by_cases a : k=j
    · rw [a,write,pin]
    have t : j+1+n=j+(n+1) := by omega
    rw [write,agree (y:=write x v (j+1) n) _ (fun i p => by
      rw [force,if_neg (by unfold edge at *;omega)])]
    exact ih _ (by omega) (by rw [t];exact b) (by rw [t];exact d)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix.Ray
