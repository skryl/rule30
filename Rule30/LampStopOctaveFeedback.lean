import Rule30.LampStopOctaveLoop

/-!
Erasing a generated high at an arbitrary round changes every later
round exactly as though the controller state had been advanced by
one at that boundary. Even after this single-cell diagnostic the
western instructions execute unchanged. All readings move west.
-/
namespace Rule30.LampStop.Octave.Stock
open TrackSpool.Quotient
open Grid.Revisit.PhaseCounter

def erase (x : Row) (n : Nat) (k : Fin 8) :=
  Tap.changed (run (run x (time n)) (3552*(8*k.val))) (location n k)

def future (x : Row) (n : Nat) (k : Fin 8) (m : Nat) (j : Fin 8) :=
  run (erase x n k) (time (m+1)-offset k+offset j) (position (n+(m+1)) j)

variable {g : Nat → Map} {x : Row} {n : Nat} {i k : Fin 8}

theorem only (x : Row) (n : Nat) (k : Fin 8) (r : Int) :
    erase x n k r≠run x (time n+offset k) r ↔ r=position n k := by
  rw [erase,Tap.changed,←run_add,←run_add]
  simp only [position,offset,Wheel.Edit.flip,HiddenTile.Cascade.set]
  split <;> simp_all

theorem Frame.switch (h : Frame x g n k) :
    Frame (run (Tap.changed (run x (3552*(8*k.val))) (location n k))
      (time 1-offset k)) g (n+1) (g n (k+1)) := by
  obtain ⟨a,b⟩ := h.tap k
  rw [(by decide : ∀ k : Fin 8,k-k=0) k] at a
  have w (r : Int) (l : r<location n k) := (a.2 r l).trans (arranged _ _ _ _ l)
  simp only [b.first] at w
  have c : At (run (Tap.changed (run x (3552*(8*k.val))) (location n k)) 3489)
      (seq g) (184*n+8*k.val+1) (location n k-1224) 1 :=
    Tap.exchange (u:=true) a.1 w
  have d := take b.rest c
  rw [remaining,next_slot,←run_add,
    show 3489+3552*(183-8*k.val)=time 1-offset k by unfold time slots offset;omega,
    show 184*n+8*k.val+1+(183-8*k.val)=slots (n+1) by unfold slots;omega,
    show location n k-1224-1224*↑(183-8*k.val:Nat)=base (n+1) by
      unfold location base slots;omega] at d
  exact d

theorem changed_future (h : Frame x g 0 i) (l : point x n k=true) (m : Nat) (j : Fin 8) :
    future x n k m j=decide (walk g (n+1) (g n (k+1)) m=j) := by
  rw [read h,decide_eq_true_eq] at l
  have a := h.advance n
  rw [Nat.zero_add,l] at a
  have b := a.switch.advance m
  rw [show n+1+m=n+(m+1) by omega] at b
  have z := b.shows j
  rw [←run_add,←run_add,show time 1-offset k+(time m+offset j)=time (m+1)-offset k+offset j by
    unfold time slots offset;omega] at z
  exact z

theorem feedback (f : Map) :
    ∃c : Encoding,∀i n k,
      let y := c.row (inputBits i)
      point y n k=decide (walk (fun _ => f) 0 i n=k) ∧
      (point y n k=true →
        (∀r,erase y n k r≠run y (time n+offset k) r ↔ r=position n k) ∧
        ∀m j,future y n k m j=decide (walk (fun _ => f) (n+1) (f (k+1)) m=j)) := by
  obtain ⟨c,a⟩ := (periodic (g:=fun _ => f) (n:=0) (p:=1) (by decide)
    (fun _ _ => rfl)).install
  exact ⟨c,fun i n k => ⟨read (a i) n k,fun h => ⟨only _ _ _,changed_future (a i) h⟩⟩⟩

end Rule30.LampStop.Octave.Stock
