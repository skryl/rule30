import Rule30.CouplerWicketListen

/-! The low site alone controls acceptance on this visit.
Restoring it high allows later visits. It excludes every
arrival through ten ticks beyond the original appointment. -/
namespace Rule30.Coupler.Wicket
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

def veto (x : Row) (a : Int) : Row := fun i => if i=a+3 then true else x i

variable {x : Row} {a i : Int}

theorem firstLow (h : ∃k,Low x a k) : ∃k,FirstLow x a k := by
  obtain ⟨k,v⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases y : ∃j,j<k ∧ Low x a j
    · obtain ⟨j,l,z⟩ := y
      exact ih j l z
    exact ⟨k,v,fun j l z => y ⟨j,l,z⟩⟩

theorem inhibited (h : Ready x a) (g : x (a+3)=false) :
    Ready (veto x a) a ∧ ¬Low (veto x a) a 0 := by
  have z := h.2.2 (h.2.1.mpr g)
  have r (j : Nat) (l : j<6) : x (a+↑j)=(54:Nat).testBit j := by
    rw [←z,word_bit _ _ l]
  have b : Base (veto x a) a 2 := by
    intro i l
    rw [veto,if_neg (by omega),h.1.1 i l]
  have u : word (veto x a) a 4=14 := by
    have a₀ : x a=false := by simpa using r 0 (by decide)
    have a₁ : x (a+1)=true := by simpa using r 1 (by decide)
    have a₂ : x (a+2)=true := by simpa using r 2 (by decide)
    simp only [word,veto,show a+1+1=a+2 by omega,show a+2+1=a+3 by omega,
      if_neg (by omega : a≠a+3),if_neg (by omega : a+1≠a+3),
      if_neg (by omega : a+2≠a+3),if_pos rfl,a₀,a₁,a₂]
    rfl
  have v : ¬fire (veto x a) a := by
    have d : x (a+4)=true := by simpa using r 4 (by decide)
    have e : x (a+5)=true := by simpa using r 5 (by decide)
    rw [fire,u]
    simp [veto,d,e]
  have y : veto x a (a+3)=true := by simp [veto]
  exact ⟨⟨⟨b,.inr (.inr u)⟩,by simp [v,y],fun p => False.elim (v p)⟩,by simp [Low,run,y]⟩

theorem missed (h : Ready x a) (g : x (a+3)=false) (s : i+14≤a)
    (l : (2-a+i)%13=1) (t : Nat) (b : ↑t<2*(a-i)+18) : ¬pulse (veto x a) i t := by
  obtain ⟨r,z⟩ := inhibited h g
  by_cases e : ∃k,Low (veto x a) a k
  · obtain ⟨k,f⟩ := firstLow e
    have p : k≠0 := fun d => z (d ▸ f.1)
    obtain ⟨u,v,q,_⟩ := timed r s l f
    exact q.2 _ (by omega)
  exact absent l (fun j _ => quiet r (fun m y => e ⟨m,y⟩) j (by omega))

end Rule30.Coupler.Wicket
