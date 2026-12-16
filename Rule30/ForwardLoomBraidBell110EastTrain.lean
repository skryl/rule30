import Rule30.ForwardLoomBraidBell110EastCatch

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

/-- A finite physical train, with one initial packet and n retries. -/
def Train (x : Row) (start drift n : Nat) :=
  ∀i,i≤n → Has (run x (start+(period+drift)*i)) 8 5 19

variable {x : Row} {start drift n k : Nat}

theorem phase (a : start≤period*k+10048) (b : period*k+10048≤start+drift*n)
    (u : drift≤6) : ∃i,i≤n ∧ period*k+10048≤start+drift*i ∧ start+drift*i≤period*k+10053 := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,by omega⟩
  | succ n ih =>
    by_cases p : period*k+10048≤start+drift*n
    · obtain ⟨i,l,v,w⟩ := ih p
      exact ⟨i,by omega,v,w⟩
    exact ⟨n+1,by omega,b,by rw [Nat.mul_succ];omega⟩

theorem Train.caught (h : Train x start drift n)
    (a : start≤period*k+10048) (b : period*k+10048≤start+drift*n)
    (u : drift≤6) : ∃i,i≤n ∧ PacketAt x (k+i) := by
  obtain ⟨i,e,v,w⟩ := phase a b u
  have g := h i e
  rw [Nat.add_mul] at g
  refine ⟨i,e,packet11001 ⟨period*k+10055-(start+drift*i),by omega,by omega,?_⟩⟩
  rw [Nat.mul_add,show period*k+period*i+(10055-(period*k+10055-(start+drift*i)))=
    start+(period*i+drift*i) by omega]
  exact g

theorem Live.retry (h : Live x true) (g : Train x start drift n)
    (a : start≤period*k+10048) (b : period*k+10048≤start+drift*n)
    (u : drift≤6) :
    ∃j,j≤k+n ∧ Fires x j ∧ First (alarm x) (due j) ∧ First (mark x) (due j) := by
  obtain ⟨i,l,p⟩ := g.caught a b u
  obtain ⟨j,r,t⟩ := h.receive p
  exact ⟨j,by omega,t⟩

/-- No alignment promise. From every starting tick, at most 10,079
packets suffice for each drift in 1 through 6. -/
theorem Live.anyPhase (h : Live x true) (g : Train x start drift 10078)
    (l : 1≤drift) (u : drift≤6) :
    ∃j,j≤(start+30)/period+10078 ∧ Fires x j ∧
      First (alarm x) (due j) ∧ First (mark x) (due j) := by
  apply h.retry g _ _ u <;> unfold period <;> omega

end Rule30.ForwardLoom.Braid.Bell110Dock.East
