import Rule30.TrackNativeCount

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

/-- The admitted packet walks to -K. At elapsed m it reads the
pair beginning at -K+a-m. Then it reverses to site zero. -/
def Packet (u : Word) (a T : Nat) (x : Message) :=
  match filter u.length a with
  | some b => x.high=b ∧ x.fresh=false ∧ T=a+a+pad u
  | none => ∃d,Low u a d ∧ T=a+delay d+(a-delay d)+pad u ∧
      (x.high=true ↔ trit u a d=0) ∧ (x.fresh=true ↔ ¬Seen u a d)

def Channel (u : Word) (p : Wire) := ∀a,0<a → Packet u a (date u a) (p a)

variable {u : Word} (h : u≠[]) {a T : Nat} {x : Message} {p : Wire}

include h in
theorem receipt (l : 0<a) :
    Packet u a T x ↔ T=date u a ∧ (x.high=true ↔ level a%3=0) ∧
      (x.fresh=true ↔ 3*u.length≤level a ∧ ∃i,a=2^i) := by
  rw [Packet,divider _ l]
  by_cases y : 3*u.length≤level a
  · rw [if_pos y];simp only [y,true_and]
    have w : Admitted u a := ⟨l,(eligible l).mpr y⟩
    have e := scan h w
    have b := cutoff h w e
    have g := count h _ y (boundAge l)
    constructor
    · rintro ⟨d,z,v,j,k⟩
      have := z.unique e;subst d
      exact ⟨by unfold date;omega,by rw [←g];exact j,k.trans (fresh h w e)⟩
    rintro ⟨z,v,j⟩
    exact ⟨_,e,by unfold date at z;omega,by rw [g];exact v,j.trans (fresh h w e).symm⟩
  rw [if_neg y]
  simp only [date,y,false_and,iff_false,Bool.not_eq_true]
  constructor
  · rintro ⟨f,g,v⟩
    exact ⟨by omega,by rw [f,decide_eq_true_eq],g⟩
  rintro ⟨v,f,g⟩
  exact ⟨Bool.eq_iff_iff.mpr (f.trans decide_eq_true_iff.symm),g,by omega⟩

include h in
theorem existsChannel : ∃p,Channel u p := by
  classical
  exact ⟨fun a => ⟨decide (level a%3=0),decide (3*u.length≤level a ∧ ∃i,a=2^i)⟩,
    fun _ l => (receipt h l).mpr ⟨rfl,decide_eq_true_iff,decide_eq_true_iff⟩⟩

end Rule30.TrackNative
