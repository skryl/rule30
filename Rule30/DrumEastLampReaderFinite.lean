import Rule30.DrumEastLampReaderControl

/-! Two finite-input versions. An eventually periodic western tail gives
exact silence forever after the last record. A blank western tail gives
the all-tick equivalence through an explicit finite horizon. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def stop (p : Program) (n : Nat) : Program :=
  fun j => if j<n then p j else (.gate 12,0)

theorem regularStop {p : Program} (h : Regular p) (n : Nat) : Regular (stop p n) := by
  intro j
  rw [stop]
  split
  · exact h j
  rfl

theorem stopState (p : Program) (a b : Bool) (n j : Nat) (l : j≤n) :
    state (stop p n) a b j=state p a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state,state,ih (by omega),show stop p n j=p j by rw [stop,if_pos (by omega)]]

theorem stopPrior (p : Program) (n j : Nat) (l : j≤n) :
    prior (stop p n) j=prior p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [priorNext,priorNext,ih (by omega),show stop p n j=p j by rw [stop,if_pos (by omega)]]

theorem stopLiteral (m : Nat → Mode) (s : Nat → Bool) (a b : Bool) (tail : Row)
    (n j : Nat) (l : j<n) :
    row (stop (mixed m s) n) a b tail (-10546-12540*(j:Int))=s j := by
  obtain ⟨c,f,e,g,h⟩ := mixedAction m s j
  have t : (stop (mixed m s) n j).1=feed (m j) c f := by rw [stop,if_pos l,e]
  have r := encoded _ a b tail j t
  rw [stopPrior _ _ _ (by omega),← h,g,point,pace _ _ (regularStop (fun _ => rfl) _)] at r
  exact Eq.trans (congrArg _ (by omega)) r

theorem truncated {p : Program} (h : Regular p) (a b : Bool) (tail : Row)
    (n t : Nat) (m : Mode) (u v : Bool) :
    report (view (row (stop p n) a b tail) t) m u v=true ↔
    t<7247+8580*n ∧ report (view (row p a b tail) t) m u v=true := by
  rw [reports,reports]
  constructor
  · rintro ⟨j,d,x,c,f,e,g⟩
    have l : j<n := by
      by_cases z : j<n
      · exact z
      rw [stop,if_neg z] at e
      cases m <;> contradiction
    rw [stop,if_pos l] at e
    rw [stopState _ _ _ _ _ (by omega)] at x
    rw [dates _ _ (regularStop h n)] at d
    exact ⟨by omega,j,d.trans (dates _ _ h).symm,x,c,f,e,g⟩
  rintro ⟨q,j,d,x,c,f,e,g⟩
  rw [dates _ _ h] at d
  have l : j<n := by omega
  exact ⟨j,d.trans (dates _ _ (regularStop h n)).symm,
    (congrArg Prod.snd (stopState p a b n j (by omega))).trans x,c,f,by rw [stop,if_pos l,e],g⟩

def halo (d v : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (coupled d v) (2*n)) a b (fun _ => false)

def patch (d v : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -10641-25080*(n:Int)≤i then halo d v a b n i else false

variable (d v : Nat → Bool) (a b : Bool) (n : Nat)

theorem repeating :
    eventuallyRepeats (halo d v a b n) ∧ ∀i,698≤i → halo d v a b n i=false := by
  constructor
  · apply periodic _ _ _ _ (2*n) 1 (by decide)
    intro i l
    rw [stop,stop,if_neg (by omega),if_neg (by omega)]
  intro i hi
  exact exterior _ a b (fun _ => false) i hi

theorem support (i : Int) (h : i< -10641-25080*(n:Int) ∨ 698≤i) :
    patch d v a b n i=false := by
  rw [patch]
  split
  · exact (repeating d v a b n).2 i (by omega)
  rfl

theorem finiteInputs (i : Nat) (l : i<2*n) :
    let x := -10546-12540*(i:Int)
    halo d v a b n x=interleave d v i ∧ patch d v a b n x=interleave d v i := by
  have e := stopLiteral alternating (interleave d v) a b (fun _ => false) (2*n) i l
  exact ⟨e,by rw [patch,if_pos (by omega)];exact e⟩

/-- The finite record stream has an eventually periodic left background
and a blank right background. It produces no spurious later records. -/
theorem finiteReports (t : Nat) (u w : Bool) :
    report (view (halo d v a b n) t) .front u w=true ↔
      ∃j,j<n ∧ t=15827+17160*j ∧ generated d v a b j=u ∧ v j=w := by
  rw [halo,truncated (fun _ => rfl),coupledReports]
  constructor
  · rintro ⟨q,j,e,y,z⟩
    exact ⟨j,by omega,e,y,z⟩
  rintro ⟨j,l,e,y,z⟩
  exact ⟨by omega,j,e,y,z⟩

def Near (x y : Row) := ∀i,-38≤i → i≤86 → x i=y i

theorem nearMarker {x y : Row} (h : Near x y) (m : Mode) (f : Bool) :
    sees x m f=sees y m f := by
  apply Bool.eq_iff_iff.mpr
  rw [seen,seen]
  constructor
  · intro g i l
    rw [g i l,h _ (by omega) (by omega)]
  intro g i l
  rw [g i l,h _ (by omega) (by omega)]

theorem nearReport {x y : Row} (h : Near x y) (m : Mode) (u w : Bool) :
    report x m u w=report y m u w := by
  rw [report,report,nearMarker h,nearMarker h,h 46 (by decide) (by decide),
    h 76 (by decide) (by decide)]

theorem nearHit {x y : Row} (h : Near x y) (m : Mode) :
    hit x m=hit y m := by
  cases m <;> simp only [hit,answer,nearMarker h,h 46 (by decide) (by decide),
    h 57 (by decide) (by decide),h 76 (by decide) (by decide),h 86 (by decide) (by decide)]

theorem nearby (t : Nat) (l : t≤7247+17160*n) :
    Near (view (patch d v a b n) t) (view (halo d v a b n) t) := by
  intro i lo _
  apply light_cone
  intro k h _
  rw [patch,if_pos (by unfold path at h;omega)]

/-- On a finite patch in a blank background all ticks up to and
including this bound are certified, with no claim beyond it. -/
theorem patchReports (t : Nat) (l : t≤7247+17160*n) (u w : Bool) :
    report (view (patch d v a b n) t) .front u w=true ↔
      ∃j,j<n ∧ t=15827+17160*j ∧ generated d v a b j=u ∧ v j=w := by
  rw [nearReport (nearby d v a b n t l),finiteReports]

end Rule30.DrumEast.Lamp.Stream.Reader
