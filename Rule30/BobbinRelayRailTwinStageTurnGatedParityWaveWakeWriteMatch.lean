import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWritePulse

/-!
On a settled register cycle each lower coordinate defines a perfect matching, by pairing the two visits that differ only on that coordinate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def flip (u : Tape) (i : Nat) : Tape := fun j => if j=i then !u j else u j

def Opposite (u v : Tape) (n i : Nat) := ∀j<n,u j=flip v i j

theorem opposite {u v : Tape} {n i : Nat} (h : Opposite u v n i) (a : i<n) :
    u i=(!v i) ∧ ∀j<n,j≠i → u j=v j := by
  refine ⟨?_,fun j l z => ?_⟩
  · rw [h i a,flip,if_pos rfl]
  rw [h j l,flip,if_neg z]

theorem cancel (u : Tape) (i : Nat) : flip (flip u i) i=u := by
  funext j
  by_cases h : j=i
  · rw [flip,if_pos h,flip,if_pos h,Bool.not_not]
  rw [flip,if_neg h,flip,if_neg h]

def Table (x : Row) (o : Int) (T t k : Nat) := read x o T (t+4*k)

variable {x : Row} {o : Int} {T t n : Nat}

theorem injective (h : Drifted x o T) (l : since x o T n≤t)
    (j k : Nat) (a : j<2^n) (b : k<2^n)
    (e : ∀i<n,Table x o T t j i=Table x o T t k i) : j=k := by
  by_cases q : j<k
  · obtain ⟨i,u,v⟩ := distinct h l j k q (by omega)
    exact False.elim (v (e i u))
  by_cases r : k<j
  · obtain ⟨i,u,v⟩ := distinct h l k j r (by omega)
    exact False.elim (v (e i u).symm)
  omega

theorem pairings (h : Drifted x o T) (l : since x o T n≤t)
    (i : Nat) (a : i<n) :
    ∃f,Paired f (2^n) ∧
      ∀k,Opposite (Table x o T t (f k)) (Table x o T t k) n i := by
  let v := Table x o T t
  have e (k : Nat) : ∃j<2^n,Opposite (v j) (v k) n i :=
    cover h l (flip (v k) i)
  let f := fun k => Classical.choose (e k)
  have r (k : Nat) : f k<2^n ∧ Opposite (v (f k)) (v k) n i :=
    Classical.choose_spec (e k)
  refine ⟨f,?_,fun k => (r k).2⟩
  intro k u
  refine ⟨(r k).1,?_,?_⟩
  · intro g
    have x := (opposite (r k).2 a).1
    rw [g] at x
    cases z : v k i <;> simp [z] at x
  apply injective h l _ _ (r (f k)).1 u
  intro j b
  change v (f (f k)) j=v k j
  rw [(r (f k)).2 j b]
  by_cases c : j=i
  · rw [flip,if_pos c,(r k).2 j b,flip,if_pos c,Bool.not_not]
  rw [flip,if_neg c,(r k).2 j b,flip,if_neg c]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
