import Rule30.DoubleRelayBobbinTrackPostWindow

/-! The computed boundary is unchanged if both experiments include
the same single-bit intervention. This gives an exact detector test
after changing either input, over the extended protected interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem edit_boundary (n : Nat) (i : Int) :
    Rightmost ((log h n).edit (part h n).x i) ((log h n).edit (row h) i)
      (-884-↑(cutoff h n)+↑(log h n).date) := by
  obtain ⟨a,b⟩ := (frontier h n).after (log h n).date
  constructor
  · simp only [Record.edit,Quiet.Beam.veto]
    split
    · exact fun e=>a (Bool.not_inj e)
    exact a
  intro j l
  simp only [Record.edit,Quiet.Beam.veto,b j l]

def overrides (x : Row) (d : Record) (u b : Bool) (j : Nat) :=
  (Fast.marker (d.edit x d.site) (64360*d.hops+482+j) ↔
    (u && !b)=true ∧ ∃m,j=36181+68144*m) ∧
  (Fast.marker (d.edit x (d.site-2)) (64360*d.hops+482+j) ↔
    (!u && b)=true ∧ ∃m,j=36181+68144*m)

include h in
theorem mount (a : Board P w) (i n j : Nat) :
    overrides (a.output i) (a.order i n) (prior P w i) (stream P w i) j := by
  let d := a.order i n
  let u := permit a.clock P w i
  have f := Mask.toggle a.x d.date d.hops u
  have g := Mask.invert a.x d.date d.hops u
  have e : run a.x d.date (here d.hops)=stream P w i := a.raw i n h
  rw [e] at f g
  rw [←a.enabled i h]
  have l := a.positive i n h
  exact ⟨Mask.reported f l j,Mask.reported g l j⟩

theorem mounted (n j : Nat) :
    overrides (part h n).x (log h n) (prior P w (log h n).rank) (stream P w (log h n).rank) j := by
  let active := fun b : Batch P w =>
    overrides b.board.x b.log (prior P w b.log.rank) (stream P w b.log.rank) j
  have ready (a : Board P w) (i v : Nat) : active (commit h a i v) := mount h a i v j
  change active (batch h n)
  cases n <;> rw [batch] <;> exact ready _ _ _

theorem sensitivity (n j : Nat) (l : (log h n).landing+j+3286≤cutoff h n) :
    overrides (row h) (log h n) (prior P w (log h n).rank) (stream P w (log h n).rank) j := by
  have m (i : Int) :
      Fast.marker ((log h n).edit (row h) i) (64360*(log h n).hops+482+j) ↔
      Fast.marker ((log h n).edit (part h n).x i) (64360*(log h n).hops+482+j) := by
    apply classified
    intro r f
    unfold Record.landing Record.receipt at l
    exact (((edit_boundary h n i).after _).2 _ (by omega)).symm
  rw [overrides,m,m]
  exact mounted h n j

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
