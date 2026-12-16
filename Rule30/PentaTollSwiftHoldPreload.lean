import Rule30.PacketLightRay
import Rule30.PentaTollSwiftHoldPeriod

/-! Two initial sites per eastern sample suffice on a family of
left-moving light rays. The leftmost possible ancestor is 6+2g.
Only the earlier samples are forced here. Their transport along
the rays to the receiver is a separate question. -/
namespace Rule30.Penta.Toll.Swift.Hold.Preload
open Diagonal.Packets (Ray)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Slope s gives sample tick s*g−65 and target tick (2s+2)*g−344. -/
def ray (s g : Nat) : Ray := ⟨6-4*(g:Int),fun i => s*i-65⟩

theorem edge (s g : Nat) : (ray s g).edge g=6+2*(g:Int) := by
  unfold Ray.edge ray
  dsimp only
  omega

def stream (s : Nat) (x : Row) : Nat → Bool
  | 0 => false
  | g+1 => (ray s (g+1)).read x (g+1)

theorem readAt (s : Nat) (x : Row) (g : Nat) (a : 65≤s*g) :
    stream s x g=run x (s*g-65) (↑(s*g:Nat)+2*(g:Int)-59) := by
  cases g with
  | zero => simp at a
  | succ g =>
    rw [stream,Ray.read,Diagonal.Packets.Ground.right,edge]
    apply congrArg (run x (s*(g+1)-65))
    dsimp only [ray]
    omega

def write (s : Nat) (v : Nat → Bool) (j : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (ray s j).force (write s v (j+1) n) j (v j)

theorem outside (s : Nat) (v : Nat → Bool) (j n : Nat) (i : Int)
    (l : 6+2*↑(j+n:Nat)≤i) : write s v j n i=false := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [write,Ray.force,edge,if_neg (by omega)]
    exact ih _ (by omega)

theorem inputs (s : Nat) (v : Nat → Bool) (j n g : Nat) (l : j≤g)
    (hi : ∀i,j+n≤i → v i=false) : (ray s g).read (write s v j n) g=v g := by
  induction n generalizing j with
  | zero =>
    rw [write,hi _ (by omega)]
    exact (ray s g).silence _ g (fun _ _ => rfl)
  | succ n ih =>
    by_cases a : g=j
    · rw [a,write,Ray.pin]
    rw [write,(ray s g).agree (y:=write s v (j+1) n) g (fun i h => by
      rw [edge] at h
      rw [Ray.force,edge,if_neg (by omega)])]
    exact ih _ (by omega) (fun i h => hi i (by omega))

def zeros : Period := ⟨[false],by decide⟩
def patch (s : Nat) (v : Nat → Bool) (n : Nat) :=
  List.ofFn (fun i : Fin (2*n) => write s v 1 n (8+i.val))

theorem size (s : Nat) (v : Nat → Bool) (n : Nat) :
    (patch s v n).length=2*n := List.length_ofFn

theorem data (p : Program) (d s : Nat) (v : Nat → Bool) (n : Nat)
    (i : Int) (l : 8≤i) : (input p d zeros).row (patch s v n) i=write s v 1 n i := by
  let j := (i-8).toNat
  have e : i=8+↑j := by unfold j;omega
  have b := eastBit p d zeros (patch s v n) j
  rw [←e] at b
  rw [b]
  simp only [patch,List.length_ofFn,List.getElem_ofFn]
  split
  · rw [e]
  rw [outside _ _ _ _ _ (by omega)]
  simp [zeros,Period.read]

theorem loaded (p : Program) (d s : Nat) (v : Nat → Bool) (n : Nat)
    (lo : v 0=false) (hi : ∀i,n<i → v i=false) :
    stream s ((input p d zeros).row (patch s v n))=v := by
  funext j
  cases j with
  | zero => rw [lo,stream]
  | succ j =>
    rw [stream,(ray s (j+1)).agree (y:=write s v 1 n) _ (fun i l =>
      data _ _ _ _ _ i (by rw [edge] at l;omega))]
    exact inputs _ _ _ _ _ (by omega) (fun i l => hi i (by omega))

end Rule30.Penta.Toll.Swift.Hold.Preload
