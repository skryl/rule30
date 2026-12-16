import Rule30.DoubleRelayBobbinTrackLatchDuoEastWave

/-! An intervention on the first high of a spatial packet delays its
arrival by exactly one tick. Conversely, setting that site alone
on an idle retry gives the full-speed arrival. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop}

theorem empty_west (h : Emitter P v H) (i d n : Nat) :
    zeros (row P v) (launch P v i d n) (anchor P v i d n-↑(2*d+2:Nat))
      (anchor P v i d n-1) := by
  intro a l r
  have b := border P v i d n
  rw [post] at b
  have z := distance P v i d
  have e := meet P v i d
  rw [anchor] at r l
  rw [←Nat.add_zero (launch P v i d n),launch,scene h (l:=by rw [anchor,launch] at b; rw [launch] at l; omega)]
  rw [launch] at r
  exact ((root P v).1.after _).2 _ (by omega)

theorem carry {y : Row} {a : Int} {d : Nat} (z : ∀i, a-↑(2*d:Nat)≤i → i<a → y i=false) :
    ∀ j, j≤d → run y j (a-↑j)=y a ∧
      ∀u, u<j → run y u (a-↑j)=false := by
  have p : ∀j, j≤d → run y j (a-↑j)=y a ∧
      zeros y j (a-↑(2*d:Nat)+↑j) (a-↑j-1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp [run],fun i m q => ?_⟩
      exact z i (by omega) (by omega)
    | succ j ih =>
      intro l
      obtain ⟨u,g⟩ := ih (by omega)
      refine ⟨?_,?_⟩
      · rw [run,Rule30.step,g _ (by omega) (by omega),g _ (by omega) (by omega),
          show a-↑(j+1:Nat)+1=a-↑j by omega,u]
        simp [localRule]
      intro i m r
      rw [run,Rule30.step,g _ (by omega) (by omega),g _ (by omega) (by omega),
        g _ (by omega) (by omega)]
      rfl
  exact fun j l => ⟨(p j l).1,fun u q => (p u (by omega)).2 _ (by omega) (by omega)⟩

/-- Western silence suffices. Retain those cells from the launch
row, choose a new payload and any eastern continuation. -/
theorem receiver (h : Emitter P v H) (i d n : Nat) {y : Row}
    (g : ∀a, anchor P v i d n-↑(2*d:Nat)≤a → a<anchor P v i d n →
      y a=run (row P v) (launch P v i d n) a) :
    ∀ j, j≤d → run y j (anchor P v i d n-↑j)=y (anchor P v i d n) ∧
      ∀u, u<j → run y u (anchor P v i d n-↑j)=false :=
  carry (fun a l r => (g a l r).trans (empty_west h i d n _ (by omega) (by omega)))

variable (P v)

def altered (i d n : Nat) :=
  Quiet.Beam.veto (row P v) (launch P v i d n) (anchor P v i d n)

theorem untouched (i d n : Nat) {a : Int} (l : a≠anchor P v i d n) :
    altered P v i d n a=run (row P v) (launch P v i d n) a := if_neg l

variable {P v}

theorem single (h : Emitter P v H) (i d n : Nat) :
    altered P v i d n (anchor P v i d n)=(!samples P v true i) := by
  have e := fan h i d n 0 (by omega)
  simp only [Nat.add_zero,Int.natCast_zero,Int.sub_zero] at e
  rw [altered,Quiet.Beam.veto,if_pos rfl,e]

theorem switched (h : Emitter P v H) (i d n : Nat) :
    ∀ j, j≤d →
      run (altered P v i d n) j (anchor P v i d n-↑j)=(!samples P v true i) ∧
      ∀u, u<j → run (altered P v i d n) u (anchor P v i d n-↑j)=false := by
  rw [←single h i d n]
  exact receiver h i d n (fun _ _ r => untouched P v i d n (Int.ne_of_lt r))

theorem toggled (h : Emitter P v H) (i d n : Nat) :
    (∀j, j<d → run (altered P v i d n) j (post P v i d n)=false) ∧
    run (altered P v i d n) d (post P v i d n)=(!samples P v true i) :=
  And.symm (switched h i d n d (Nat.le_refl _))

theorem delayed (h : Emitter P v H) {i : Nat} (b : samples P v true i=true) (d n : Nat) :
    (∀j, j<d+1 → run (altered P v i d n) j (post P v i d n)=false) ∧
    run (altered P v i d n) (d+1) (post P v i d n)=true := by
  have z : ∀a, anchor P v i d n+1-↑(2*(d+1):Nat)≤a → a<anchor P v i d n+1 →
      altered P v i d n a=false := by
    intro a l r
    by_cases e : a=anchor P v i d n
    · rw [e,single h,b];rfl
    exact (untouched P v i d n e).trans (empty_west h i d n _ (by omega) (by omega))
  have e := carry z (d+1) (Nat.le_refl _)
  have g := anchor_word h i d n
  simp only [bar,List.cons.injEq] at g
  rw [show anchor P v i d n+1-↑(d+1:Nat)=post P v i d n by unfold post; omega,
    untouched P v i d n (by omega),g.2.2.1,b] at e
  exact And.symm e

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
