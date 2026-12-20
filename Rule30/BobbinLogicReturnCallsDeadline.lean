import Rule30.BobbinLogicReturnCallsDriver

/-! Every interior gap of an autonomous aligned driver must be a
different timer. Its first required phase advance depends only on
its distance from the head, even over arbitrary intervening bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
open HiddenTile.Ivy.Fifo (Word)
open Action (act)
open Drift (Sends)
set_option Elab.async false

def history (w : Word) := w.flatMap eastPath

theorem history_length (w : Word) : (history w).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [history,List.flatMap_cons,List.length_append,←history,ih,
      show (eastPath b).length=12 by cases b <;> rfl,List.length_cons,Nat.mul_succ,Nat.add_comm]

variable {b : Bool} {n i : Nat} {w : Word} {f g : Code}

theorem append_before (l : i<n) (w : Word) (g : Code) : append n w g i=g i := by
  induction n generalizing i g with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by omega) (tail g)

theorem Transfers.internal (h : Transfers b n w f g) (l : i+1<n) :
    Sends (eastPath b) (f (i+2)) (eastPath b) (g (i+1)) := by
  obtain ⟨u,v,_,_,a⟩ := h
  have y := a (i+1) (by omega)
  rw [port,if_neg (by simp),finish,if_neg (by omega),place,tail,tail,required,append_before l] at y
  exact y

theorem Transfers.shift (h : Transfers false n w f g) (l : i<n) (q : Digit) :
    act (f (i+1)) [q]=[if i=0 then q+1 else q] := by
  rw [Action.act,Action.act,Action.translate]
  cases i with
  | zero =>
    obtain ⟨u,v,_,_,a⟩ := h
    have k := (a 0 (by omega)).1
    rw [finish,if_neg (by omega)] at k
    have e : (send 0 (f 1)).write=1 := (List.cons.inj k).1
    rw [e,if_pos rfl]
  | succ i =>
    have k := (h.internal l).1
    have e : (send 1 (f (i+2))).write=1 := (List.cons.inj k).1
    rw [Action.translate] at e
    rw [if_neg (Nat.succ_ne_zero _)]
    exact congrArg (fun d => [d]) ((show ∀a b : Digit,1+a=1 → b+a=b by decide) _ q e)

variable {p : CTS.Program} (d : Driver p) {t : Nat}

theorem Driver.clock (h : d.valid t n f) (l : i+1<n) (w : Word) (a : w.length≤i)
    (q : Digit) :
    act (f (i+1)) (history w++[q]) =
      history w++[if w.length=i then q+1 else q] := by
  induction w generalizing t i n f with
  | nil =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨_,y,_⟩ := d.renew t m f h false
    simpa [history,eq_comm] using y.shift (i:=i) (by omega) q
  | cons b w ih =>
    rw [List.length_cons] at a
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    obtain ⟨g,y,v⟩ := d.renew t m f h b
    have k := y.internal (i:=j) (by omega)
    have e := ih v (i:=j) (by rw [length];split <;> omega) (by omega)
    rw [history,List.flatMap_cons,←history,List.append_assoc,Action.extend,k.1,k.2,e,
      List.append_assoc,List.length_cons]
    simp only [Nat.succ.injEq]

theorem Driver.distinct (h : d.valid t n f) {j : Nat} (l : i<j) (r : j+1<n) :
    f (i+1)≠f (j+1) := by
  intro e
  let w := List.replicate i false
  have m : w.length=i := List.length_replicate
  have x := d.clock h (i:=i) (by omega) w (by omega) 0
  have y := d.clock h r w (by omega) 0
  rw [e,y,if_pos m,if_neg (by omega)] at x
  exact (show (0 : Digit)≠0+1 by decide) (List.cons.inj (List.append_cancel_left x)).1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
