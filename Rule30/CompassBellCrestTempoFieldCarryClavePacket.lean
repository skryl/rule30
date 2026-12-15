import Rule30.CompassBellCrestTempoFieldCarryClaveArrival

/-! The compiled tape agrees at every aligned step up through the first marked symbol. Once a packet is present, later appends cannot disturb its arrival. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


open Siren (plain encode packet)
open Rule30.Plan (Target)

theorem aligned (p : Target) (i j : Nat) (w : Word)
    (h : ∀k,k<i → ¬p.marked (Siren.after (Seal.state p j w) k)) :
    (Siren.after (packet p j (plain w)) (4*i)).tape=
      encode (Siren.after (Seal.state p j w) i).tape := by
  induction i generalizing w j with
  | zero => rfl
  | succ i ih =>
    cases w with
    | nil =>
      change (iterateSource CTS.next (Seal.state _ _ []) _).tape=
        encode (iterateSource CTS.next (Seal.state _ _ []) _).tape
      rw [Seal.frozen,Seal.frozen];rfl
    | cons b w =>
      rw [show 4*(i+1)=4+4*i by omega,Siren.add _ 4,Siren.regular _ _ _ _ (h 0 (by omega)),
        Siren.after,Siren.after,iterateSource,Seal.consume]
      apply ih
      intro k l
      have a := h (k+1) (by omega)
      rw [Siren.after,iterateSource,Seal.consume] at a
      exact a

theorem atStep (p : Target) (i : Nat) (w : Word)
    (h : ∀k,k<i → ¬p.marked (Siren.after (CTS.initial p.prog w) k)) :
    (Siren.after (Siren.start p w) (4*i)).tape=
      encode (Siren.after (CTS.initial p.prog w) i).tape := by
  rw [Siren.source,Seal.begin]
  apply aligned
  rwa [Seal.begin] at h

theorem pass {p : CTS.Program} (x : CTS.Config p) (u v : Word) (e : x.tape=u++v) :
    ∃z : Word,(Siren.after x u.length).tape=v++z := by
  induction u generalizing x v with
  | nil => exact ⟨[],by simp [Siren.after,iterateSource,e]⟩
  | cons b u ih =>
    obtain ⟨z,q⟩ := drops x (show x.tape=b::(u++v) from e)
    rw [List.append_assoc] at q
    obtain ⟨z',q'⟩ := ih _ _ q
    exact ⟨z++z',by rw [List.length_cons,Siren.after,iterateSource,←Siren.after,q',List.append_assoc]⟩

theorem concat (u v : Word) : encode (u++v)=encode u++encode v := by
  simp [encode,plain,Siren.join]

theorem readHead {p : CTS.Program} (x : CTS.Config p) (u v : Word)
    (e : x.tape=u++v) (i : Nat) (l : i<u.length) :
    (Siren.after x i).tape.head?=u[i]? := by
  induction i generalizing x u v with
  | zero => cases u <;> simp [Siren.after,iterateSource,e] at *
  | succ i ih =>
    cases u with
    | nil => simp at l
    | cons b u =>
      obtain ⟨z,q⟩ := drops x (show x.tape=b::(u++v) from e)
      rw [List.append_assoc] at q
      rw [List.length_cons] at l
      exact ih _ _ _ q (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
