import Rule30.CompassGrowthCounterStoredTimer

/-!
Every tick is accounted for. On the ordinary orbit initialize the
external scalar to one. On later observation ticks the only quantity
saved is the new countdown, computed from the current physical crop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
open Ruler (frame add)

def date (g : Nat) (u : Window) (n : Nat) := g+elapsed u n+1

variable {k : Nat} {p : Program k} {c : State k} {u : Window} {s : Nat → Crop}
  {x : Row} {g : Nat}

theorem read_at (h : Live p c u) (a : Motion s x) (b : Top x)
    (e : u.data=frame x g) (n : Nat) :
    let t := date g u n
    let v := align (s t)
    let d := source p c n
    report v=⟨k,p,d⟩ ∧ bit v=expected p d ∧
      (alarm v=true ↔ Two.stopped p d) ∧
      date g u (n+1)=t+1+jump v := by
  have r := h.visits n
  let y := state u n
  have j : (post y).data=frame x (date g u n) := by
    rw [date,Nat.add_assoc,add,←e]
    exact r.1
  have l := Fast.post_ready (h.trajectory n).1
  obtain ⟨q,f,z,d⟩ := observe (a (date g u n)) b l j
  obtain ⟨_,c0,i,_,alarm0,_,w⟩ := r
  refine ⟨q.trans c0,f.trans i,?_,?_⟩
  · rw [z];exact alarm0
  rw [d,date,date,←w,cost]
  omega

theorem due (h : Live p c u) (a : Motion s x) (b : Top x)
    (e : u.data=frame x g) (t : Nat) :
    remaining s (g+1) t=0 ↔ ∃ n, t=date g u n :=
  exact_dates s _ _ (by simp [date,elapsed]) (fun n => (read_at h a b e n).2.2.2) t

theorem all_ticks (h : Live p c u) (a : Motion s x) (b : Top x)
    (e : u.data=frame x g) (t : Nat) :
    fire s (g+1) t=true ↔
      ∃ n, t=date g u n ∧ Two.stopped p (source p c n) := by
  rw [fire,Bool.and_eq_true,decide_eq_true_iff,due h a b e]
  constructor
  · rintro ⟨⟨n,rfl⟩,f⟩
    exact ⟨n,rfl,(read_at h a b e n).2.2.1.mp f⟩
  rintro ⟨n,rfl,f⟩
  exact ⟨⟨n,rfl⟩,(read_at h a b e n).2.2.1.mpr f⟩

theorem loaded (p : Program k) (c : State k) :
    Stream (sample (start (input p c))) (code.row (input p c)) := by
  rw [started,prepare]
  apply stream
  exact ready (program p) (w:=0) Scale.Fresh.single (save p c)

theorem exact (p : Program k) (c : State k)
    (a : Stream s (code.row (input p c))) (t : Nat) :
    fire s 1 t=true ↔
      ∃ n, t=elapsed (start (input p c)) n+1 ∧ Two.stopped p (source p c n) := by
  rw [prepare] at a
  rw [started]
  simpa only [date,Nat.zero_add] using
    all_ticks (installed p c) a.motion (upper p c) (g:=0) (Ruler.origin _).symm t

theorem equivalent (p : Program k) (c : State k)
    (a : Stream s (code.row (input p c))) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ t, fire s 1 t=true := by
  constructor
  · rintro ⟨n,d⟩
    exact ⟨_,(exact p c a _).mpr ⟨n,rfl,d⟩⟩
  rintro ⟨t,f⟩
  obtain ⟨n,_,h⟩ := (exact p c a t).mp f
  exact ⟨n,h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
