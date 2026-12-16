import Rule30.PentaTwinCalendar

/-! One list of report dates for every input. At first the queue heads
on this calendar are zero. They then give successive source predicates,
one per date. Every halt is reported forever. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program state)
open HiddenTile.Ivy.Fifo (line)
variable {Q : Type} [DecidableEq Q] {p : Program Q}

def scheduled (d : Timing p) (s : Two.Config Q) (m : Nat) :=
  delay (warmup d m) (bits d s (capacity m))

def receive (d : Timing p) (w : List Bool) (j : Nat) :=
  (line (Binary.source d.P) w (date d 1 j)).head?

theorem early (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) {m j : Nat}
    (e : j<2*m) : receive d (scheduled d s m) j = some false :=
  delay_zero _ _ (before_start d wide e)

theorem shifted (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) (m n : Nat) :
    receive d (scheduled d s m) (2*m+n) =
      (line (Binary.source d.P) (bits d s (capacity m)) (date d (capacity m) n)).head? := by
  rw [receive,scheduled,aligned d wide,delay_right _ _ (warmup_mod d m)]

theorem detected (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) {m : Nat}
    (e : 2^s.x+2^s.y+3≤capacity m) (j : Nat) :
    receive d (scheduled d s m) j = some true ↔
      2*m≤j ∧ Two.stopped p (state p s (j-2*m)) := by
  by_cases k : j<2*m
  · rw [early d wide s k]
    exact iff_of_false (by decide) (fun h => Nat.not_le_of_lt k h.1)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [shifted d wide,sample d s _ e,Nat.add_sub_cancel_left]
  exact iff_and_self.mpr (fun _ => Nat.le_add_right _ _)

theorem scheduled_live (d : Timing p) (s : Two.Config Q) {m : Nat}
    (e : 2^s.x+2^s.y+3≤capacity m) (t : Nat) :
    line (Binary.source d.P) (scheduled d s m) t ≠ [] := by
  by_cases k : t<warmup d m
  · intro a
    have b : (line (Binary.source d.P) (scheduled d s m) t).head?=some false :=
      delay_zero _ _ k
    rw [a] at b
    contradiction
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [scheduled,delay_right _ _ (warmup_mod d m)]
  exact never_empty d s _ e n

theorem scheduled_retry (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) {m : Nat}
    (e : 2^s.x+2^s.y+3≤capacity m) (service : Nat → Prop)
    (live : ∀n,∃j,n≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ receive d (scheduled d s m) j=some true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨j,_,_,k⟩
    exact ⟨j-2*m,((detected d wide s e j).mp k).2⟩
  rintro ⟨n,z⟩
  obtain ⟨j,h,a⟩ := live (cut+2*m+n)
  exact ⟨j,by omega,a,(detected d wide s e j).mpr
    ⟨by omega,stopped_later (n:=n) z (by omega)⟩⟩

def install (d : Timing p) (s : Two.Config Q) := scheduled d s (s.x+s.y+1)

theorem universal_calendar (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) :
    (∃ j, receive d (install d s) j=some true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  simpa [install] using scheduled_retry d wide s (fits s.x s.y) (fun _ => True)
    (fun n => ⟨n,Nat.le_refl _,trivial⟩) 0

theorem steady (d : Timing p) (wide : 20*d.F ≤ d.A) (s : Two.Config Q) :
    (∃ i, ∀ j, i≤j → receive d (install d s) j=some true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨i,u⟩
    exact (universal_calendar d wide s).mp ⟨i,u i (Nat.le_refl _)⟩
  rintro ⟨n,z⟩
  refine ⟨2*(s.x+s.y+1)+n,?_⟩
  intro j l
  exact (detected d wide s (fits s.x s.y) j).mpr
    ⟨by omega,stopped_later (n:=n) z (by omega)⟩

end Rule30.Penta.Twin
