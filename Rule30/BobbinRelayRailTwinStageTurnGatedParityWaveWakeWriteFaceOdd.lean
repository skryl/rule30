import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFacePanel

/-!
The raw control table has an AND subtable for each selected pair, up to fixed polarities and a choice of the other lower bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Surface (v : Nat → Tape) (g : Tape) (n i j : Nat) :=
  ∃w p q c,∀a b : Bool,∃k<2^n,
    Panel (v k) w n i j (a ^^ p) (b ^^ q) ∧ g k=(c ^^ (a && b))

variable {n i j : Nat} {f r : Nat → Nat} {v : Nat → Tape} {g : Tape}

theorem odd (a : Paired f (2^n)) (b : Paired r (2^n))
    (h : ∀k,Opposite (v (f k)) (v k) n i) (u : ∀k,Opposite (v (r k)) (v k) n j)
    (l : i<n) (m : j<n) (e : i≠j)
    (w : parity g (2^n)=true) : Surface v g n i j := by
  obtain ⟨k,y',z,d⟩ := choose (u:=fun k => v k i) a b
    (fun k _ => (opposite (h k) l).1)
    (fun k _ => (opposite (u k) m).2 i l e) w
  obtain ⟨p,q,c,t⟩ := shape (fun x y => g (slot f r k x y)) d
  refine ⟨v k,p,q ^^ v k j,c,?_⟩
  intro x y
  refine ⟨_,fits a b y' (x ^^ p) (y ^^ q),?_,t _ _⟩
  rw [←Bool.xor_assoc y q]
  exact view h u l m e k z _ _

variable {x : Row} {o : Int} {T t : Nat}

theorem restriction (h : Drifted x o T) (l : since x o T n≤t)
    (w : parity (line x o T n t) (2^n)=true)
    (a : i<n) (b : j<n) (e : i≠j) :
    Surface (Table x o T t) (line x o T n t) n i j := by
  obtain ⟨f,p,g⟩ := pairings h l i a
  obtain ⟨r,q,y⟩ := pairings h l j b
  exact odd p q g y a b e w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
