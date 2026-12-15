import Rule30.CompassBellApertureSevenTorchPacket

/-!
The entire packet is present at startup. This theorem uses the
ordinary Rule 30 orbit at every tick, including each request.
-/
namespace Rule30.Watched.Control.Seven.Edge.Torch
open Rotor (site cost length Loaded Veto)

def Records (r : Nat) : List Bool → Row → Prop
  | [],_ => True
  | b::cs,s =>
    s (site (remaining r cs))=(!b) ∧ Veto (remaining r cs) b s ∧
      Records r cs (run s (length b))

def combined (r : Nat) (cs : List Bool) (s : Row) := mix 0 s (packet r cs)

variable {r : Nat} {cs : List Bool} {s : Row}

theorem release (h : Loaded s (remaining r cs+2)) (b : Bool)
    (u : 1≤lower r (b::cs)) :
    let j := remaining r cs
    let x := combined r (b::cs) s
    x (site j)=(!b) ∧ Veto j b x ∧
    (∀ i<length b,¬alarm.fires (run x i)) ∧
    run x (length b)=combined r cs (run (Rotor.act j b s) (length b)) := by
  let j := remaining r cs
  have v := etherPacket r cs b (finite r cs)
  have a := quietFront h b
  have e : lower r (b::cs)=lower r cs-18*↑(length b) := by
    rw [lower,lower,cost];omega
  have same {d : Nat} := shared (d:=d) a v
  simp only [combined,packet,exchange]
  refine ⟨?_,?_,?_,delivery a v (period b)⟩
  · have p := same (d:=0) (Nat.zero_le _) (site j) (.inr (by unfold upper site j;omega))
    rw [run,run] at p
    rw [p]
    cases b <;> simp [Rotor.act,flip,h.site,j]
  · rw [Veto,same (Nat.le_of_lt (positive b)) (Rotor.contact j) (.inr (by unfold upper Rotor.contact j;omega)),
      same (Nat.le_of_lt (positive b)) (Rotor.contact j+1) (.inr (by unfold upper Rotor.contact j;omega))]
    exact h.veto b
  intro i p
  have q := (h.advance b).quiet i p
  rw [Watched.alarm_iff] at q ⊢
  rw [same (Nat.le_of_lt p) 0 (.inl (by omega)),same (Nat.le_of_lt p) 1 (.inl (by omega))]
  exact q

theorem transmit (h : Loaded s (remaining r cs)) (u : 1≤lower r cs) :
    let x := combined r cs s
    Records r cs x ∧ (∀ i<cost cs,¬alarm.fires (run x i)) ∧ Loaded (run x (cost cs)) r := by
  induction cs generalizing s with
  | nil =>
    have e : combined r [] s=s := by funext i;exact base rfl
    dsimp only [cost,Records]
    rw [e]
    exact ⟨trivial,by intro i a;omega,h⟩
  | cons b cs ih =>
    have a : Loaded s (remaining r cs+2) := by
      rw [show remaining r cs+2=remaining r (b::cs) by unfold remaining;simp;omega];exact h
    obtain ⟨v,f,q,g⟩ := release a b u
    obtain ⟨k,l,p⟩ := ih (Rotor.loaded (a.advance b)) (by rw [lower,cost] at u;unfold lower;omega)
    dsimp only [Records,cost]
    rw [run_add,g]
    refine ⟨⟨v,f,k⟩,?_,p⟩
    intro i w
    by_cases z : i<length b
    · exact q i z
    rw [show i=length b+(i-length b) by omega,run_add,g]
    exact l _ (by omega)

theorem stable (h : Loaded s (remaining r cs)) (u : 1≤lower r cs) :
    Stable (combined r cs s) := by
  intro i l
  rw [combined,base ((finite r cs).lower _ (by omega)),h.ready _ l]

end Rule30.Watched.Control.Seven.Edge.Torch
