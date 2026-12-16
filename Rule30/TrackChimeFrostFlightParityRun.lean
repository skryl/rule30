import Rule30.TrackChimeFrostFlightParityTimer

/-! The main reader advances on packet three or five, possibly
after a write. The selected packet and then every eighth packet
advance through to the next station. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line cursor)
def cost (P : CTS.Program) (i : Nat) (b : Bool) :=
  Snap.pack (Snap.app P (cursor P i) (some b))

def heated (hot : Bool) (k : Nat) := if k=0 then hot else true

inductive Station (P : CTS.Program) (f : Stream) : Nat → Nat → Bool → Prop
  | initial : Station P f 0 0 false
  | next {i n hot b y} :
      Station P f i n hot → head f hot i n=some b →
      delay f hot i (direct i n b) (cost P i b) y →
      Station P f (i+1) y (heated hot (cost P i b))

variable {w : Word} {n i : Nat} {b hot : Bool} {f : Stream} {P : CTS.Program}

theorem launch (h : Feed w f) (l : mode w i (Online.start P w i) hot)
    (g : (line P w i).head?=some b) (y : Nat) :
    delay f hot i (direct i (Online.start P w i) b) (cost P i b) y ↔
      y=Online.start P w (i+1) := by
  have z : line P w i≠[] := by intro e;rw [e] at g;contradiction
  have t := Online.atStart P w i
  have v := Online.atStart P w (i+1)
  have r : age w+Online.start P w (i+1)=date P w (i+1) := v
  have a : age w+Online.start P w i=date P w i := t
  rw [Flight.step _ _ _ z,order,send,g] at r
  obtain ⟨d,u,e⟩ := List.exists_cons_of_ne_nil z
  rw [e,List.head?_cons] at g
  cases g
  rw [e] at t
  rw [cost,delayed h t l,forward]
  rw [spacing,e] at r
  change _=_+Online.gapAt i [b]+Snap.pack _*Online.period i (b::u) ↔ _
  unfold Online.gapAt Online.period
  simp only [List.head?_cons]
  omega

theorem sound (h : Feed w f) (s : Station P f i n hot) :
    Online.Good P w i ∧ n=Online.start P w i ∧ mode w i n hot := by
  induction s with
  | initial =>
    exact ⟨Online.initial _ _,(immediate _ _).symm,Nat.zero_le _⟩
  | @next i n hot b y s d r ih =>
    obtain ⟨a,rfl,l⟩ := ih
    have g := Online.atStart P w i
    rw [correctHead h g l] at d
    have z : line P w i≠[] := by intro e;rw [e] at d;contradiction
    refine ⟨Online.advance _ _ _ a z,(launch h l d y).mp r,?_⟩
    obtain ⟨v,u,e⟩ := List.exists_cons_of_ne_nil z
    rw [e,List.head?_cons] at d
    cases d
    rw [e] at g
    rw [cost,delayed h g l] at r
    rw [r,heated,cost]
    split
    · rename_i e
      rw [e,Nat.zero_mul,Nat.add_zero]
      exact keep l b
    exact written g (by omega)

theorem advance (h : Feed w f) (s : Station P f i n hot) (l : line P w i≠[]) :
    ∃j,Station P f (i+1) (Online.start P w (i+1)) j := by
  obtain ⟨_,rfl,k⟩ := sound h s
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil l
  have z : (line P w i).head?=some b := by rw [e];rfl
  exact ⟨_,.next s ((correctHead h (Online.atStart ..) k).trans z) ((launch h k z _).mpr rfl)⟩

end Rule30.TrackChime.Frost.Flight.Parity
