import Rule30.TwoSixValveDispatch

/-!
A one-cell intervention at the gate output. The continuation,
its retained plan and all other cells are identical. On both
physical futures the selected destination appears at the same
log address. The two observation times may differ. The edit
need not preserve the earlier log or the permanent source lane.
-/
namespace Rule30.Two.Six.Valve
open Ray (Label Table)
open Ray.Field (Board Calibrated)
open Rail.Early (size slots target symbol)
open Log (Entry Loaded)
open Ruler (frame)

def set (u : Board) (b : Bool) : Board := ⟨force u.row (-2) b,u.width⟩

def flip (u : Board) := set u (!u.row (-2))

theorem only (u : Board) (j : Int) : (flip u).row j≠u.row j ↔ j= -2 := by
  simp [flip,set,force]
  rintro rfl
  rfl

theorem imposed (u : Board) (b : Bool) : (set u b).row (-2)=b := by simp [set,force]

theorem calibrated_set {s : Board} (h : Calibrated s) {t : Nat} (l : 77≤t) (b : Bool) :
    Calibrated (set (s.after t) b) := by
  obtain ⟨j,g⟩ := (h.after t).head
  refine ⟨⟨j,?_⟩,?_⟩
  · intro i a
    simp only [set,force,if_neg (by omega : ¬i= -2)]
    exact g _ a
  obtain ⟨k,e,c⟩ := h.endAt
  have p : k≤14 := Int.le_of_not_gt (fun r => Bool.noConfusion (c.1.symm.trans (h.empty _ r)))
  have a := Ray.Field.marked c t
  refine ⟨_,show 14-↑(set (s.after t) b).width≤k-2*↑t by simp only [set,Board.after];omega,?_,?_⟩
  · simp only [set,force,if_neg (by omega : ¬k-2*↑t= -2)]
    exact a.1
  intro i f
  simp only [set,force,if_neg (by omega : ¬i= -2)]
  exact a.2 _ f

variable {m : Nat}

def Plan.destination (c : Plan m) (s : Board) :=
  Pilot.Cone.label m (Log.cell s (Ray.ROM.length m)) c.count

def Plan.duration (c : Plan m) (s : Board) :=
  let q := (c.pick s).1
  let k := 2^c.address-c.elapsed
  k+2^c.address*rounds (s.after k) c.address (target q) (size q)

theorem Plan.physical (c : Plan m) (u : Board) :
    c.mark u=u.after (c.duration u) := by
  rw [mark,continueAt,paint,Log.after_add]
  rfl

theorem Plan.present (c : Plan m) {u : Board} (h : Calibrated u) :
    let s := c.mark u
    Log.cell s (Ray.ROM.length m) c.count=6 ∧ c.destination s=(c.pick u).1 := by
  let q := (c.pick u).1
  let v := u.after (2^c.address-c.elapsed)
  have g := (matched (show Calibrated v from h.after _) c.address (target q) (size q)).2
  apply Rail.Early.marker
  intro j l
  have a (k : Nat) (b : k<3) :
      (c.mark u).read (Log.address (Ray.ROM.length m) (c.count+j)+k)=
        (symbol q j).testBit k := by
    have t : 3*j+k<size q := by change j<slots q at l;unfold size;omega
    rw [show Log.address (Ray.ROM.length m) (c.count+j)+k=c.address+(3*j+k) by
      unfold address Log.address;omega]
    exact (g _ t).trans (by rw [target,show (3*j+k)/3=j by omega,show (3*j+k)%3=k by omega])
  let i := Log.address (Ray.ROM.length m) (c.count+j)
  change Log.triple ((c.mark u).read (i+0)) ((c.mark u).read (i+1)) ((c.mark u).read (i+2))=_
  unfold i
  rw [a _ (by decide),a _ (by decide),a _ (by decide)]
  exact Log.decode _ (by unfold symbol;split <;> decide)

structure Report (c : Plan m) (u : Board) (q : Label m) : Prop where
  positive : 0<c.duration u
  marker : Log.cell (u.after (c.duration u)) (Ray.ROM.length m) c.count=6
  label : c.destination (u.after (c.duration u))=q

theorem report (c : Plan m) {u : Board} (h : Calibrated u) (l : c.elapsed<2^c.address) :
    Report c u (c.pick u).1 := by
  have e := c.present h
  dsimp only at e
  rw [c.physical] at e
  exact ⟨by simp only [Plan.duration];omega,e.1,e.2⟩

variable {p : Table m} {a : Entry m} {s : Board}

theorem fork (h : Loaded s p a) (r : Head s) :
    let u := signal s m
    let c := plan s m
    let b := zero (Six.data a.2 0) (Ray.selects (p a.1))
    (∀ j, (flip u).row j≠u.row j ↔ j= -2) ∧
      Report c u (Finite.step p a).1 ∧
      Report c (flip u) (choose a.1 (p a.1) (!b)).1 := by
  dsimp only
  refine ⟨only _,?_,?_⟩
  · have g : Calibrated (signal s m) := (Log.calibration_at h).after _
    have t := report (plan s m) g (fits h r)
    rw [chosen h r] at t
    exact t
  have g : Calibrated (flip (signal s m)) := by
    unfold flip signal
    apply calibrated_set (Log.calibration_at h)
    rw [info h]
    simp only [ticks];omega
  have t := report (plan s m) g (fits h r)
  have e : (plan s m).pick (flip (signal s m))=
      choose a.1 (p a.1) (!(zero (Six.data a.2 0) (Ray.selects (p a.1)))) := by
    rw [Plan.pick,flip,imposed,reading h r,info h]
  rw [e] at t
  exact t

end Rule30.Two.Six.Valve
