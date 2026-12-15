import Rule30.CompassBellPortPulse

/-!
The physical row stores a self-delimiting pair consisting of the
program and its initial word. The same decoding works at every
later time. Distinct inputs cannot be mere phases of one moving
trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Pulse (Word pack parse parsed)
open Plan (Target)
open Quick.Priority.Timed (job unpack_job)
open Ruler (frame)

def tag (p : Target) (w : Word) := pack w (format p)

def unpack (v : Word) := (load (parse v).2,(parse v).1)

theorem cat (w v z : Word) : pack w v++z=pack w (v++z) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [pack,pack,List.cons_append,List.cons_append,ih]

theorem readField (u : Word) (l : List Word) (i : Nat) (h : i<l.length) :
    field (rows l++u) i=l[i] := by
  induction l generalizing i with
  | nil => contradiction
  | cons w v ih =>
    cases i with
    | zero => rw [rows,cat,field,parsed]; rfl
    | succ i =>
      rw [rows,cat,field,parsed]
      exact ih i (by simpa using h)

theorem extended (p : Target) (u : Word) : load (format p++u)=p := by
  have e (n : Nat) (v : Word) : job n v++u=job n (v++u) := by
    simp [job]
  rw [load,format,e,e,e,unpack_job]
  simp only [unpack_job]
  have r : (fun i : Fin p.prog.size =>
      field (rows (List.ofFn p.prog.rules)++u) i.val)=p.prog.rules := by
    funext i
    rw [readField _ _ _ (by simp),List.getElem_ofFn]
  rw [r,assembled]

theorem decoded (p : Target) (w u : Word) : unpack (tag p w++u)=(p,w) := by
  rw [tag,cat,unpack,parsed]
  dsimp only
  rw [extended]

def query (B : Nat) (x : Row) := unpack (scan B x)

theorem reads (p : Target) (w : Word) (t : Nat) {n : Nat} (h : (tag p w).length≤n) :
    query n (frame (master (tag p w)) t)=(p,w) := by
  obtain ⟨u,e⟩ := preserved (tag p w) t h
  rw [query,e,decoded]

theorem distinct (p q : Target) (u v : Word) (t s : Nat)
    (h : frame (master (tag p u)) t=frame (master (tag q v)) s) : p=q ∧ u=v := by
  let n := (tag p u).length+(tag q v).length
  have a := reads p u t (n:=n) (by unfold n; omega)
  rw [h,reads q v s (by unfold n; omega),Prod.mk.injEq] at a
  exact ⟨a.1.symm,a.2.symm⟩

theorem length_bound (d : Word) : d.length≤margin d := by
  have e (c : Lane) (w : Word) : (c.write w).a+↑w.length≤c.a := by
    induction w generalizing c with
    | nil => simp [Lane.write]
    | cons a w ih =>
      have f := ih (c.put a)
      have g := (c.put_range a).2
      rw [Lane.write,List.length_cons]
      omega
  have h := e base d
  change (base.write d).a+↑d.length≤ -12 at h
  have j := ((base.write d).put_range true).2
  unfold margin board
  omega

theorem observed_bound (d : Word) {t B : Nat} (h : Span.covers (frame (master d) t) B) :
    margin d+2*t≤B := by
  by_cases a : margin d+2*t≤B
  · exact a
  have z := h (-↑(margin d)-2*↑t) (by omega)
  rw [frame,show -(↑(margin d):Int)-2*↑t+↑t= -↑(margin d)-↑t by omega,
    ((edge d).after t).1] at z
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
