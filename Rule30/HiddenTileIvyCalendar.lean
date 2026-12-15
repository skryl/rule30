import Rule30.HiddenTileIvyPrimitive
import Rule30.HiddenTileIvyReplay

/-! Compare whole turns for a repeating control table. The program
may have any positive number of instructions. A single veto may
fall in either turn, strictly between them or elsewhere. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (state Feed Strike)

def Schedule (r : Nat → Row) (f : Feed) (n : Nat) (b : Nat → Slot) :=
  ∀k,∃v : Nat → Row,Round v (b k) (f (n+k)) (supply f (n+k+1)) ∧
    ∀t,t<period → r (period*k+t) probe=v t probe

def Compares (r : Nat → Row) (p : Nat) (b : Nat → Slot) :=
  ∀k t,t<period →
    (r (period*k+t+period*p) 0≠r (period*k+t) 0 ↔ differs (b (k+p)) (b k) t)

variable {r s : Nat → Row} {x : Row} {f : Feed} {i : Slot} {b : Nat → Slot}
  {n k d j p : Nat}

theorem Aligned.schedule (g : Aligned x f n i) : Schedule (run x) f n (state f n i) := by
  intro k
  exact ⟨run (orbit x k),(g.after k).ready.round,fun t _ => by rw [run_add,orbit]⟩

theorem Aligned.filteredSchedule (g : Aligned x f n i) (a : marked x k) (v : Strike d j) :
    Schedule (edit x k d j) f n (updated f n i k) := by
  intro q
  rcases Nat.lt_trichotomy q k with z|rfl|z
  · obtain ⟨w,h,e⟩ := g.schedule q
    rw [updated,if_pos z]
    refine ⟨w,h,fun t l => ?_⟩
    rw [edit,Alder.change,if_pos (by unfold period at *;omega),e t l]
  · have h := (g.after q).ready
    rw [g.index a] at h
    rw [updated,if_neg (by omega),if_pos rfl]
    exact ⟨Twig.change (orbit x q) d j,h.changed v,fun t _ => by rw [edit.turn]⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  rw [updated.after,show n+(k+1+u)=n+k+1+u by omega]
  obtain ⟨w,h,e⟩ := (g.restart a v).schedule u
  refine ⟨w,h,fun t l => ?_⟩
  rw [Nat.mul_add,Nat.add_assoc,edit.after _ _ _ _ _ v]
  exact e t l

theorem Schedule.compare (g : Schedule r f n b) (q : Repeats f 0 p)
    (a : ∀t,r t probe=s t 0) : Compares s p b := by
  intro k t l
  obtain ⟨w,h,e⟩ := g k
  obtain ⟨v,m,u⟩ := g (k+p)
  have z : Repeats f (n+k+1) p := ⟨q.1,fun x _ => q.2 x (by omega)⟩
  rw [←Nat.add_assoc,q.2 _ (by omega),show n+k+p+1=n+k+1+p by omega,z.same] at m
  rw [←a,←a,show period*k+t+period*p=period*(k+p)+t by rw [Nat.mul_add];omega,u t l,e t l]
  exact m.diff h l

theorem Ready.compareClock (g : Ready x f i) (q : Repeats f 0 p) : Compares (run x) p (state f 0 i) :=
  (Aligned.schedule g).compare q (trace x)

theorem Ready.changedCompare (g : Ready x f i) (q : Repeats f 0 p)
    (a : occupied x k) (v : Strike d j) : Compares (veto x k d j) p (updated f 0 i k) :=
  (Aligned.filteredSchedule g (k:=k) a v).compare q (editedTrace x k d j)

end Rule30.HiddenTile.Ivy
