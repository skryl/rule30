import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteReplay

/-!
An odd table on the lower words contains a two-variable restriction of odd parity for every chosen pair of variables.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Collect the parity of a matched pair at its low endpoint. -/
def collapse (f : Nat → Nat) (u g : Tape) (k : Nat) :=
  if u k then false else g k ^^ g (f k)

variable {n : Nat} {f : Nat → Nat} {u g : Tape}

theorem collect (a : Paired f n) (h : ∀k<n,u (f k)=(!u k)) (g : Tape) :
    parity (collapse f u g) n=parity g n := by
  have v : parity (fun k => collapse f u g k ^^ g k) n=false := by
    apply even a
    intro i l
    rw [collapse,collapse,h i l,(a i l).2.2]
    cases u i <;> cases g i <;> cases g (f i) <;> rfl
  rw [combine] at v
  cases b : parity g n <;> cases c : parity (collapse f u g) n <;> simp [b,c] at v ⊢

theorem choose {r : Nat → Nat} (a : Paired f n) (b : Paired r n)
    (h : ∀k<n,u (f k)=(!u k)) (j : ∀k<n,u (r k)=u k)
    (e : parity g n=true) :
    ∃k<n,u k=false ∧ (g k ^^ g (f k))≠(g (r k) ^^ g (f (r k))) := by
  obtain ⟨k,w,z⟩ := sensitive b ((collect a h g).trans e)
  rw [collapse,collapse,j k w] at z
  cases x : u k with
  | true => simp [x] at z
  | false =>
    rw [x] at z
    exact ⟨k,w,x,Ne.symm z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
