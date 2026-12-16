import Rule30.PacketSpatialEncode

/-! Encode arbitrary finite sample streams on successively disjoint
left-moving rays. The leftmost ancestors advance by six sites.
Sample times may be chosen independently on each ray. -/
namespace Rule30.Diagonal.Packets

structure Ray where
  offset : Int
  time : Nat → Nat

namespace Ray
set_option Elab.async false
set_option maxHeartbeats 2000000
variable (r : Ray)

def edge (j : Nat) : Int := 6*(j:Int)+r.offset
def read (x : Row) (j : Nat) := Ground.right x (r.time j) (r.edge j)

theorem agree {x y : Row} (j : Nat) (e : ∀i,r.edge j≤i → x i=y i) : r.read x j=r.read y j :=
  Spatial.cone (fun _ _ => e _ (by omega))

def force (x : Row) (j : Nat) (a : Bool) : Row := fun i =>
  if i=r.edge j then xor (x i) (xor (r.read x j) a) else x i

theorem pin (x : Row) (j : Nat) (a : Bool) : r.read (r.force x j a) j=a := by
  by_cases h : r.read x j=a
  · have b : r.force x j a=x := by
      funext i
      simp [force,h]
    rw [b,h]
  apply Classical.byContradiction
  intro d
  have e : r.read (r.force x j a) j=r.read x j := by
    cases s : r.read x j <;> cases v : r.read (r.force x j a) j <;>
      cases a <;> simp_all
  have z : r.force x j a (r.edge j)=x (r.edge j) :=
    Spatial.cancel (fun l hl _ => by rw [force,if_neg (by omega)]) e
  rw [force,if_pos rfl] at z
  cases s : r.read x j <;> cases t : x (r.edge j) <;> cases a <;> simp_all

def write (x : Row) (v : Nat → Bool) (j : Nat) : Nat → Row
  | 0 => x
  | n+1 => r.force (write x v (j+1) n) j (v j)

theorem outside (x : Row) (v : Nat → Bool) (j n : Nat) (i : Int)
    (l : i<r.edge j ∨ r.edge (j+n)≤i) : r.write x v j n i=x i := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [write,force,if_neg (by unfold edge at *;omega)]
    exact ih _ (by unfold edge at *;omega)

theorem silence (x : Row) (j : Nat) (h : ∀i,r.edge j≤i → x i=false) : r.read x j=false := by
  have z (t : Nat) : run (fun _ => false) t=fun _ => false := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rw [r.agree (y:=fun _ => false) j h,read,Ground.right,z]

theorem inputs (x : Row) (v : Nat → Bool) (j n k : Nat) (l : j≤k)
    (b : ∀i,r.edge (j+n)≤i → x i=false) (d : ∀i,j+n≤i → v i=false) :
    r.read (r.write x v j n) k=v k := by
  induction n generalizing j with
  | zero =>
    rw [write,d _ (by omega)]
    exact r.silence _ k (fun i a => b i (by unfold edge at *;omega))
  | succ n ih =>
    by_cases a : k=j
    · rw [a,write,pin]
    have t : j+1+n=j+(n+1) := by omega
    rw [write,r.agree (y:=r.write x v (j+1) n) _ (fun i p => by
      rw [force,if_neg (by unfold edge at *;omega)])]
    exact ih _ (by omega) (by rw [t];exact b) (by rw [t];exact d)

end Ray
end Rule30.Diagonal.Packets
