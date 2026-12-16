import Rule30.DoubleRelayBobbinTrackPostDovetailClock

/-! Every served appointment on the common west is an actual moving read on the final row. Site 164 gives the generated bit, the edited copy gives its complement, and the stationary beacon repeats it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Service
variable {α : Type} (s : Service α) (n : Nat)
local notation "A" => s.visit n
local notation "D" => s.stamp n
local notation "C" => s.clock A
local notation "W" => s.payload A
local notation "T" => s.tile n

theorem through (j : Int) (l : (D).west≤j) :
    (T).output s A n j=s.row A j := by
  have q := (T).image s A n j l
  refine q.trans (s.fixed (n+1) _ j ?_)
  unfold Tile.limit Tile.edge
  rw [stop]
  unfold Record.west at l
  omega

theorem current :
    let i := (D).rank
    Reader.tick C s.source W i=(D).date ∧ Reader.pin C s.source W i=(D).site := by
  intro i
  let c := (T).clock s A
  have h := ((T).room s A n).1
  have a : ∀j≥c.tap (3*i+1),c.x j=(C).x j :=
    fun j l => ((T).preserve s A n j l).symm.trans (s.through n j (Int.le_trans h l))
  obtain ⟨k,f⟩ := Reader.stable c (s.ongoing A) (z:=C) rfl rfl i a
  exact ⟨k.symm,f.symm.trans ((T).site s A n)⟩

theorem seen :
    (D).seen (s.row A) true (heads s.source W (s.rank (s.index n))) :=
  (D).survives (s.through n) ((T).heard s A n)

variable (a : α) {n : Nat}

theorem read (e : s.visit n=a) :
    run (s.row a) (s.stamp n).receipt 164=heads s.source (s.payload a) (s.rank (s.index n)) := by
  subst a
  simpa only [Bool.true_and] using (s.seen n).2.2.1.1

theorem toggle (e : s.visit n=a) :
    let d := s.stamp n
    run (d.edit (s.row a) d.site) (64360*d.hops) 164=
      (!run (s.row a) d.receipt 164) := by
  subst a
  intro d
  have u := (s.seen n).2.2.2.1.1
  rw [Bool.true_and] at u
  exact u.trans (congrArg (!·) (s.read _ (n:=n) rfl).symm)

theorem retries (e : s.visit n=a) (m : Nat) (l : m≤n) :
    Fast.marker (s.row a) ((s.stamp n).landing+(36181+68144*m)) ↔
      run (s.row a) (s.stamp n).receipt 164=true := by
  subst a
  have q := (s.seen n).2.2.1.2 (36181+68144*m)
    (by change _≤36181+68144*n;omega)
  exact q.trans (and_iff_left (show ∃k,36181+68144*m=36181+68144*k from ⟨m,rfl⟩) |>.trans
    (by rw [Bool.true_and,s.read _ (n:=n) rfl]))

theorem detect (H : Prop)
    (pos : (∃j,heads s.source (s.payload a) (s.rank j)=true) ↔ H)
    (permanent : H → ∃k,∀j,k≤j → heads s.source (s.payload a) (s.rank j)=true)
    (cut : Nat) :
    (∃n,cut≤n ∧ s.visit n=a ∧ run (s.row a) (s.stamp n).receipt 164=true) ↔ H := by
  constructor
  · rintro ⟨i,_,e,q⟩
    exact pos.mp ⟨s.index i,(s.read a e).symm.trans q⟩
  intro h
  obtain ⟨k,v⟩ := permanent h
  obtain ⟨i,l,e⟩ := s.fair a (k+cut)
  have q := (s.bounds i).1
  exact ⟨i,by omega,e,(s.read a e).trans (v _ (by omega))⟩

end Service

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
