import Rule30.TrackNextResult

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

/-- At a fixed nonnegative lab site wait for the first high.
Reject if the next bit is low. Otherwise accept on the first low. -/
def Arm (x : Row) (i a : Nat) := ∃s,
  First (fun t => run x t i=true) 0 s ∧ s+2≤a ∧
    First (fun t => run x t i=false) (s+1) a

theorem first (u : Word) (i : Nat) :
    First (fun t => run (input u) t i=true) 0 i := by
  refine ⟨Nat.zero_le _,(TrackStripe.right u i).1,?_⟩
  intro s _ l p
  rw [(TrackStripe.right u s).2 _ (by omega)] at p;cases p

theorem evenWindow (u : Word) (i : Nat) (e : i%2=0) (t : Nat)
    (l : i≤t) (r : t≤i+body u+2) :
    run (input u) t i=false ↔ t=i+body u+2 := by
  have f := TrackStripe.frame u t (↑i-↑t)
    (by unfold edge;omega)
  rw [Ruler.frame,Int.sub_add_cancel] at f
  have z := TrackStripe.even u;unfold edge at z
  rw [f,TrackStripe.phaseBit,input]
  split <;> simp <;> omega

theorem oddReject (u : Word) (i : Nat) (e : i%2=1) :
    run (input u) (i+1) i=false := by
  have g := TrackStripe.frame u (i+1) (-1) (by unfold edge;omega)
  rw [Ruler.frame,show (-1:Int)+↑(i+1:Nat)=i by omega] at g
  rw [g,TrackStripe.phaseBit,if_neg (by omega)]
  exact decide_eq_false (by omega)

theorem arm (u : Word) (i a : Nat) :
    Arm (input u) i a ↔ i%2=0 ∧ a=i+body u+2 := by
  have r (e : i%2=0) :
      First (fun t => run (input u) t i=false) (i+1) (i+body u+2) := by
    refine ⟨by omega,(evenWindow u i e _ (by omega) (by omega)).mpr rfl,?_⟩
    intro t l z v
    have := (evenWindow u i e t (by omega) (by omega)).mp v;omega
  constructor
  · rintro ⟨s,g,y,v⟩
    have := g.unique (first u i);subst s
    have z : i%2=0 := by
      by_cases g : i%2=1
      · exact False.elim (v.2.2 _ (Nat.le_refl _) (by omega) (oddReject u i g))
      omega
    exact ⟨z,v.unique (r z)⟩
  rintro ⟨e,rfl⟩
  exact ⟨_,first u i,by omega,r e⟩

end Rule30.TrackPost
