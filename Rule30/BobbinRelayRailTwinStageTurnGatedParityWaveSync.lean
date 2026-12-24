import Rule30.BobbinRelayRailTwinStageTurnGatedParityWave

/-!
Twenty aligned cells of any phase synchronize every possible predecessor. A full aligned window always begins within the next 28 cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pair (x : Tape) (i : Nat) := (x i,x (i+1))

def fromPair (x : Tape) (ab : Bool × Bool) : Nat → Bool × Bool
  | 0 => ab
  | i+1 =>
    let p := fromPair x ab i
    (p.2, x i ^^ (p.2 || p.1))

theorem liftPair {x y : Tape} {j : Nat}
    (h : ∀i, drift x (j+i)=y i) (i : Nat) :
    pair x (j+i)=fromPair y (pair x j) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fromPair,←ih,←h i,←Nat.add_assoc]
    simp only [drift,pair,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem lock (p : Nat) (a b c d : Bool) :
    fromPair (band p) (a,b) 20=fromPair (band p) (c,d) 20 := by
  have f : ∀q : Fin 4,∀u v,
      fromPair (band q.val) (u,v) 20=fromPair (band q.val) (false,false) 20 := by
    decide +kernel
  rw [phase p]
  exact (f ⟨p%4,by omega⟩ a b).trans (f ⟨p%4,by omega⟩ c d).symm

theorem tied {j : Nat} (x y : Tape) (u : pair x j=pair y j)
    (h : ∀i≥j,drift x i=drift y i) : ∀i≥j,x i=y i := by
  intro i l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  let z := fun n => drift y (j+n)
  have t : pair x (j+k)=pair y (j+k) := by
    rw [liftPair (y:=z) (fun i => h _ (by omega)),u]
    exact (liftPair (y:=z) (x:=y) (fun i => rfl) k).symm
  exact congrArg Prod.fst t

theorem backward {x : Tape} {p j : Nat}
    (h : ∀i≥j,drift x i=band (p+1) i) : ∀i≥j+48,x i=band p i := by
  let m := 28*(j/28+1)
  have e (i : Nat) : band (p+1) (m+i)=band (p+1) i :=
    rotation _ _ _ (by unfold m;omega)
  have a (i : Nat) : drift x (m+i)=band (p+1) i :=
    (h _ (by unfold m;omega)).trans (e i)
  have b (i : Nat) : drift (band p) (m+i)=band (p+1) i := by
    rw [advance,e]
  have z : pair x (m+20)=pair (band p) (m+20) := by
    rw [liftPair a,liftPair b]
    exact lock _ _ _ _ _
  intro i l
  apply tied _ _ z _ _ (by unfold m;omega)
  intro k u
  rw [advance,h _ (by unfold m at u;omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
