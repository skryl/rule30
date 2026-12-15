import Rule30.CompassSirenGrow
import Rule30.CompassBellCrestTempoFieldCarryClaveEdit

/-! For any Siren program, the first appended flag gives an exact first head-pair date. It is independent of everything appended during the wait. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


open Siren (Burst flag encode)
open Rule30.Plan (Target)

def pair (w : Word) := ∃u : Word,w=true::true::u
def arrives {p : CTS.Program} (x : CTS.Config p) (t : Nat) :=
  pair (Siren.after x t).tape ∧ ∀i,i<t → ¬pair (Siren.after x i).tape

theorem drops {p : CTS.Program} (x : CTS.Config p) {b : Bool} {w : Word}
    (e : x.tape=b::w) : ∃z : Word,(CTS.next x).tape=w++z := by
  cases b <;> simp [CTS.next,e]

theorem waitPair {p : CTS.Program} (x : CTS.Config p) (w v : Word)
    (e : x.tape=w++false::true::true::v) (h : ¬Burst w) :
    arrives x (w.length+1) := by
  induction w generalizing x v with
  | nil =>
    obtain ⟨z,q⟩ := drops x (show x.tape=false::true::true::v from e)
    refine ⟨⟨v++z,q⟩,?_⟩
    intro i l
    have : i=0 := by simpa using l
    subst i
    simp [Siren.after,iterateSource,e,pair]
  | cons b w ih =>
    obtain ⟨z,q⟩ := drops x (show x.tape=b::(w++false::true::true::v) from e)
    rw [List.append_assoc] at q
    have k := ih (CTS.next x) (v++z) q (fun a => h ((Siren.step _ _).mpr (Or.inr a)))
    refine ⟨k.1,?_⟩
    intro i l
    cases i with
    | succ i =>
      rw [List.length_cons] at l
      exact k.2 _ (by omega)
    | zero =>
      change ¬pair x.tape
      rw [e]
      cases w with
      | nil => simp [pair]
      | cons c u =>
        rintro ⟨t,g⟩
        obtain ⟨rfl,f⟩ := List.cons.inj g
        obtain ⟨rfl,_⟩ := List.cons.inj f
        exact h ⟨[],u,rfl⟩

theorem firstPair (p : Target) (w : Word) (i : Nat)
    (h : Siren.First p (CTS.initial p.prog w) i) :
    let x := Siren.start p w
    let u := (Siren.after (CTS.initial p.prog w) i).tape
    arrives x (4*(i+u.length)+1) := by
  dsimp only
  obtain ⟨v,g,_,_,e,_⟩ := Siren.generated p w i h
  have a : ¬Burst (false::false::false::encode v) := by
    simpa only [Siren.falseBit] using Siren.clear v
  have k := waitPair _ _ [false] e a
  have l : 4*(i+(Siren.after (CTS.initial p.prog w) i).tape.length)+1=
      4*i+1+((false::false::false::encode v).length+1) := by
    rw [g]
    simp only [Seal.state,List.length_cons,Siren.size];omega
  rw [l,arrives,Siren.add _ (4*i+1)]
  refine ⟨k.1,?_⟩
  intro n b c
  by_cases f : n<4*i+1
  · have d : Burst (Siren.after (Siren.start p w) n).tape := by
      obtain ⟨u,r⟩ := c
      exact ⟨[],u,r⟩
    exact (Nat.not_lt_of_ge (show n≤4*i by omega))
      ((Siren.exactFirst p w i h n).mp ((Siren.test _).mpr d))
  rw [show n=4*i+1+(n-(4*i+1)) by omega,Siren.add] at c
  exact k.2 _ (by omega) c

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
