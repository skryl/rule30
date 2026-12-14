import Rule30.PortWriteStream
import Rule30.PacketSpatial

/-!
Close the left exterior for an eventually periodic program. A
record may be wider than its duration. The direction in which
information can be read is independent of this period proof.
-/

namespace Rule30.PortWrite
open Diagonal.Packets
open Diagonal.Packets.Spatial

def Cyclic (p : Script) (i m : Nat) := ∀ k≥i, p (k+m)=p k

variable {p : Script} {i m : Nat}

theorem Cyclic.loop (h : Cyclic p i m) : tape p (i+m)=tape p i := by
  have same (n k : Nat) (le : i≤k) : fill p (k+m) n=fill p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [fill,fill,h k le,show k+m+1=k+1+m by omega,ih _ (by omega)]
  funext j
  exact congrFun (same _ _ (Nat.le_refl i)) j

def zone (p : Script) (i : Nat) := date p i+reach p i

theorem further (p : Script) (i m : Nat) :
    date p i+m ≤ date p (i+m) ∧ reach p i+m ≤ reach p (i+m) := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ m ih =>
    rw [← Nat.add_assoc i,date,reach,Card.duration,Card.width]
    omega

theorem origin (v : Bits) (p : Script) (i : Nat) (l : Int)
    (h : l ≤ -↑(zone p i)) :
    Ground.right (start p v) (date p i) l = tape p i (l+zone p i) := by
  have e := (orbit p v i).1 (l+zone p i) (by omega)
  rw [move,show l+↑(zone p i)-↑(reach p i) = l+↑(date p i) by unfold zone;omega] at e
  exact e

private theorem close {x : Row} {d t s : Nat} {a : Int} (pos : 0<d)
    (eq : ∀ l≤a, Ground.right x t l=Ground.right x s (l+d)) :
    Determined x a (max (2*t) (d+2*s)) := by
  intro u hu v hv e
  apply cancel (t:=t) (fun w hw le => e w hw (by omega))
  rw [eq u hu,eq v hv]
  apply cone
  intro l hl
  have b := e (d+l) (by omega) (by omega)
  rwa [Int.natCast_add,← Int.add_assoc,← Int.add_assoc] at b

def cap (p : Script) (i m : Nat) :=
  zone p (i+m) +
  2^(max (2*date p (i+m)) (zone p (i+m)-zone p i+2*date p i))

theorem Cyclic.exterior (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, 0<b ∧ a+b≤cap p i m ∧
      ∀ j≥a,tape p 0 (-(↑(j+b:Nat)))=tape p 0 (-↑j) := by
  let x := start p (fun _ => false)
  let d := zone p (i+m)-zone p i
  have g := further p i m
  have lt : zone p i < zone p (i+m) := by unfold zone;omega
  have pd : 0<d := by unfold d;omega
  have eq : ∀ l≤ -↑(zone p (i+m)), Ground.right x (date p (i+m)) l =
      Ground.right x (date p i) (l+↑d) := by
    intro l hl
    unfold x
    rw [origin _ _ _ _ hl,origin _ _ _ _ (by unfold d;omega),h.loop,
        show l+↑d+↑(zone p i)=l+↑(zone p (i+m)) by unfold d;omega]
  obtain ⟨r,b,u,v,f⟩ := (close pd eq).repeats
  refine ⟨zone p (i+m)+r,b,u,?_,?_⟩
  · unfold cap
    unfold d at v
    omega
  intro j hj
  have a := f (-↑j) (by omega)
  unfold x start at a
  rw [load,load,if_pos (by omega),if_pos (by omega),show -(j:Int)-↑b= -↑(j+b:Nat) by omega] at a
  exact a

end Rule30.PortWrite
