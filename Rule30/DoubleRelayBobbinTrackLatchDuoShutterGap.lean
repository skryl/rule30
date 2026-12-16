import Rule30.DoubleRelayBobbinTrackLatchDuoResult

/-! Two high samples fourteen padded commands apart require no check
of the intervening commands, phase or program length residue. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j : Nat}

set_option synthInstance.maxSize 4096 in
private theorem widths : ∀p : Fin 8,∀n : Fin 9,
    let d := n.val+6
    let z := d+post p.val true+pre (p.val+d) true
    Bell.valid p.val d → 9≤z ∧ (z=14 ↔ p.val=4 ∧ d=14) := by
  simp only [Bell.valid]
  decide +kernel

theorem length (h : Emitter P v H) (g : Bell.Adj (initial P v) i j) :
    let z := pos P v j-pos P v i
    9≤z ∧ (z=14 ↔ i%8=4 ∧ j-i=14) := by
  have y := Bell.legal h g
  have l := y.1
  have r := y.2.1
  have a := widths ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at a ⊢
  rw [next_gap g]
  rw [show j-i-6+6=j-i by omega,show post (i%8) true=post i true by
    unfold post;rw [show i%8%4=i%4 by omega],
    show pre (i%8+(j-i)) true=pre j true by
      unfold pre;rw [show (i%8+(j-i))%4=j%4 by omega]] at a
  exact a y

theorem apart (h : Emitter P v H) (a : High (initial P v) i) (b : High (initial P v) j)
    (l : i<j) : pos P v i+9≤pos P v j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : ∀k,i<k → k<j → ¬High (initial P v) k
    · have := (length h ⟨a,b,l,z⟩).1
      omega
    apply Classical.byContradiction
    intro q
    apply z
    intro k r s u
    have y := ih k s u r
    have := grows P v s
    omega

theorem identify (h : Emitter P v H) (a : samples P v true i=true)
    (b : samples P v true (i+14)=true) :
    ∃j,pos P v j=i ∧ Bell.Adj (initial P v) j (j+14) ∧ j%8=4 := by
  obtain ⟨j,u,rfl⟩ := (receive h true i).mp a
  obtain ⟨k,y,e⟩ := (receive h true _).mp b
  have l : j<k := by
    rcases Nat.lt_trichotomy j k with z|rfl|z
    · exact z
    · omega
    have := grows P v z
    omega
  have g : Bell.Adj (initial P v) j k := by
    refine ⟨u,y,l,?_⟩
    intro n f r p
    have := apart h u p f
    have := apart h p y r
    omega
  obtain ⟨m,r⟩ := (length h g).2.mp (by omega)
  rw [show k=j+14 by omega] at g
  exact ⟨j,rfl,g,m⟩

theorem sound (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (a : samples P v true i=true) (b : samples P v true (i+14)=true) : H := by
  obtain ⟨_,_,g,f⟩ := identify h a b
  exact Edge.required h s g f (by omega)

theorem repeatable (h : Emitter P v H) (s : ¬H → Edge.Last P v) (cut : Nat) :
    (∃i,cut≤i ∧ samples P v true i=true ∧ samples P v true (i+14)=true) ↔ H := by
  constructor
  · rintro ⟨i,_,a,b⟩
    exact sound h s a b
  intro u
  obtain ⟨j,z⟩ := h.stable u
  let k := j+40*cut
  have r : iterateSource CTS.next (initial P v) k=seed P := (z cut).1
  have p : k%8=0 := by rw [←Clock.phase h k,r];rfl
  have g := (Edge.terminal r).1
  have q := (length h g).2.mpr ⟨by omega,by omega⟩
  have l := bound P v (k+20)
  have f : cut≤pos P v (k+20) := by unfold pos k;unfold k at l;omega
  refine ⟨_,f,(receive h true _).mpr ⟨_,g.1,rfl⟩,(receive h true _).mpr ⟨_,g.2.1,?_⟩⟩
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
