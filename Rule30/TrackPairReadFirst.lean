import Rule30.TrackPairReadPosition

/-! First positive sample, with the second photograph taking
precedence at any tied position. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

def wins (p : CTS.Program) (x : Row) (z : Word) (i : Nat) :=
  live p z i ∧ value p x z i true=true ∧ value p x z i false=false ∧
  ∀j,j<i → ∀a,value p x z j a=false

theorem winner (x y : Row) (r : Int) (n : Nat) :
    pick x y r n=(true,false) ↔
    ∃i : Nat,i<n ∧ x (r-i-1)=true ∧ y (r-i-1)=false ∧
      ∀j : Nat,j<i → x (r-j-1)=false ∧ y (r-j-1)=false := by
  constructor
  · intro u
    rcases history x y r n with ⟨v,_⟩|⟨k,f⟩
    · rw [u] at v;contradiction
    rw [u] at f
    have l := f.1
    have d : r-n≤k := by
      by_cases g : k<r-n
      · have h := before f g
        rw [u] at h
        contradiction
      omega
    let i := (r-k-1).toNat
    refine ⟨i,by unfold i;omega,?_,?_,?_⟩
    · rw [show r-i-1=k by unfold i;omega];exact f.2.2.1
    · rw [show r-i-1=k by unfold i;omega];exact f.2.2.2.1
    intro j e
    exact f.2.2.2.2 _ (by unfold i at e;omega) (by omega)
  rintro ⟨i,l,u,v,b⟩
  apply latch (i:=r-i-1) _ (by omega)
  refine ⟨by omega,.inl rfl,u,v,?_⟩
  intro k d e
  have t := b (r-k-1).toNat (by omega)
  rwa [show r-↑(r-k-1).toNat-1=k by omega] at t

theorem succeeds (p : CTS.Program) (x : Row) (z : Word) :
    trial p x (proposal z) ↔ ∃i,wins p x z i := by
  have a : a (panel p)
      ((panel p).after x (delay (proposal z) (written p (proposal z)))) (3*(proposal z).length)=
      (panel p).after x (date p z true) := ((panel p).plus _ _ _).symm
  have b : b (panel p)
      ((panel p).after x (delay (proposal z) (written p (proposal z)))) (3*(proposal z).length)=
      (panel p).after x (date p z false) := ((panel p).plus _ _ _).symm
  rw [trial,observe,a,b,winner]
  constructor
  · rintro ⟨r,i,l,u,v,d⟩
    refine ⟨i,⟨l,r⟩,u,v,?_⟩
    intro j e c
    cases c
    · exact (d j e).2
    exact (d j e).1
  rintro ⟨i,⟨l,r⟩,u,v,d⟩
  exact ⟨r,i,l,u,v,fun j e => ⟨d j e true,d j e false⟩⟩

variable {p : CTS.Program} {z v : Word} {i j : Nat} {a b : Bool}

theorem near (r : ready p z) (t : ready p v) (u : day p z i a<day p v j b) :
    slot (panel p) z i≤slot (panel p) v j := by
  by_cases k : slot (panel p) v j<slot (panel p) z i
  · have m : start (slot (panel p) v j+1)≤start (slot (panel p) z i) := ordered k
    have h := (window r i a).1
    have g := (window t j b).2
    omega
  omega

theorem old (r : ready p z) (a : Bool) (u : j<i) :
    day p z j a<day p z i true := by
  have l := ordered (show slot (panel p) z j+1≤slot (panel p) z i by unfold slot;omega)
  exact Nat.lt_trans (window r j a).2 (Nat.lt_of_le_of_lt l (window r i true).1)

theorem prior (l : live p z i) (k : live p v j)
    (d : beginAt p z<day p v j a) (e : day p v j a<day p z i true) :
    z=v ∧ (j<i ∨ (j=i ∧ a=false)) := by
  have g : base (panel p) z≤slot (panel p) v j := by
    by_cases f : slot (panel p) v j<base (panel p) z
    · have b : start (slot (panel p) v j+1)≤beginAt p z := ordered f
      have r := (window k.2 j a).2
      omega
    omega
  obtain ⟨rfl,m⟩ := inside l.1 k.1 g (near k.2 l.2 e)
  refine ⟨rfl,?_⟩
  by_cases h : j=i
  · subst j
    cases a
    · exact .inr ⟨rfl,rfl⟩
    omega
  exact .inl (by omega)

theorem noMarker (l : live p z i)
    (d : beginAt p z<beginAt p v) (e : beginAt p v<day p z i true) : False := by
  have g : base (panel p) z≤base (panel p) v := by
    by_cases h : base (panel p) v<base (panel p) z
    · exact False.elim (Nat.not_lt_of_ge (ordered (Nat.le_of_lt h)) d)
    omega
  have b : base (panel p) v≤slot (panel p) z i := by
    by_cases h : slot (panel p) z i<base (panel p) v
    · have q : start (slot (panel p) z i+1)≤beginAt p v := ordered h
      have r := (window l.2 i true).2
      omega
    omega
  have f := (inside l.1 (room (panel p) v).1 g b).1
  subst v
  omega

end Rule30.TrackPairRead.Serial
