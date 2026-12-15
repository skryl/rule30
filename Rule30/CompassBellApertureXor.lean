import Rule30.CompassBellApertureXorGate

/-!
Any finite series of timed comparisons. Each pad is measured in
100-tick units, including the comparison. All entries have fresh
operands. A missed test restores the register and leaves the entire
remaining instruction stream in place. On exhaustion the final probe
cannot fire.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Xor

open Watched (alarm)
open Watched.Control (First Gap hold hold_length input probe plan encoding)
open Watched.Control.Store (Held packet stored)

def duration (xs : List Pair) := (xs.map Pair.pad).sum
def Quiet (xs : List Pair) := ∀ x∈xs, x.a=x.b
def Valid (xs : List Pair) := ∀ x∈xs, 4≤x.pad

def program : List Pair → List Nat
  | [] => probe
  | x::xs => gate x (program xs)

def row (xs : List Pair) : Row := input (program xs) 82

def code (pairs : List Bool → List Pair) : Encoding :=
  encoding (fun u => program (pairs u)) (fun _ => 82 <<< 1)

theorem cons (x : Pair) (xs : List Pair) :
    duration (x::xs)=x.pad+duration xs := by simp [duration]

theorem append (xs ys : List Pair) :
    duration (xs++ys)=duration xs+duration ys := by
  induction xs with
  | nil => simp [duration]
  | cons x xs ih => rw [List.cons_append,cons,ih,cons,Nat.add_assoc]

theorem valid_cons (x : Pair) (xs : List Pair) :
    Valid (x::xs) ↔ 4≤x.pad ∧ Valid xs := by simp [Valid]

theorem valid_append (xs ys : List Pair) :
    Valid (xs++ys) ↔ Valid xs ∧ Valid ys := by simp [Valid,List.mem_append,or_imp,forall_and]

theorem quiet_cons (x : Pair) (xs : List Pair) :
    Quiet (x::xs) ↔ x.a=x.b ∧ Quiet xs := by simp [Quiet]

theorem quiet_append (xs ys : List Pair) :
    Quiet (xs++ys) ↔ Quiet xs ∧ Quiet ys := by simp [Quiet,List.mem_append,or_imp,forall_and]

private theorem size (x : Pair) (cs : List Nat) :
    (plan (gate x cs)).length=4*pre x+300+4*x.b.toNat+(plan cs).length := by
  have e (o : Watched.Control.Store.Instruction) (ds : List Nat) :
      (plan (packet o++ds)).length=100+(plan ds).length := by
    simpa [Watched.Control.Store.train,Watched.Control.Store.assemble] using
      Watched.Control.Store.duration [o] ds
  rw [gate,hold_length,e,e,hold_length,e]
  omega

theorem length (xs : List Pair) (v : Valid xs) :
    (plan (program xs)).length=100*duration xs+60 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [valid_cons] at v
    rw [program,size,ih v.2,cons,pre]
    cases e : x.b <;> simp <;> omega

theorem installed (pairs : List Bool → List Pair) (w : List Bool) :
    (code pairs).row w=row (pairs w) := by
  have e (xs : List Pair) : (plan (program xs)).length%2=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [program,size];omega
  exact Watched.Control.encoded (fun u => program (pairs u)) (fun _ => 82 <<< 1) w (e _)

theorem seed : Held 82 false := ⟨by unfold Watched.Locked;decide +kernel,rfl⟩

theorem chain (xs ys : List Pair) (h : Quiet xs) (v : Valid xs)
    {w : Nat} (a : Held w false) :
    ∃ z, Held z false ∧ Gap (input (program (xs++ys)) w)
      (100*duration xs) (input (program ys) z) := by
  induction xs generalizing w with
  | nil => exact ⟨w,a,Gap.refl _⟩
  | cons x xs ih =>
    rw [quiet_cons] at h
    rw [valid_cons] at v
    obtain ⟨_,u,g⟩ := pass x (program (xs++ys)) a.lock v.1 h.1
    obtain ⟨_,r,s⟩ := ih h.2 v.2 u
    rw [cons,Nat.mul_add]
    exact ⟨_,r,g.trans s⟩

theorem resume (xs ys : List Pair) (h : Quiet xs) (v : Valid xs) :
    ∃ z, Held z false ∧ Gap (row (xs++ys))
      (100*duration xs) (input (program ys) z) :=
  chain xs ys h v seed

theorem operands (xs ys : List Pair) (x : Pair) (h : Quiet xs)
    (v : Valid (xs++x::ys)) :
    let z := run (row (xs++x::ys)) (100*duration xs+meet x)
    z (-1)=x.b ∧ z 2=x.a := by
  obtain ⟨_,p,r⟩ := resume xs (x::ys) h ((valid_append ..).mp v).1
  dsimp only
  rw [run_add,r.eq,program]
  exact together x _ p.lock

theorem output (xs ys : List Pair) (x : Pair) (h : Quiet xs)
    (v : Valid (xs++x::ys)) :
    let t := 100*(duration xs+x.pad-1)
    let y := row (xs++x::ys)
    run y t 2=(x.a ^^ x.b) ∧ ∀ j<t, ¬alarm.fires (run y j) := by
  rw [valid_append,valid_cons] at v
  obtain ⟨_,p,r⟩ := resume xs (x::ys) h v.1
  obtain ⟨_,a,g⟩ := evaluated x (program ys) p.lock v.2.1
  have b := r.trans g
  dsimp only
  rw [show 100*(duration xs+x.pad-1)=100*duration xs+100*(x.pad-1) by omega,b.eq]
  exact ⟨stored _ a,b.silent⟩

theorem first (xs ys : List Pair) (x : Pair) (h : Quiet xs) (b : x.a≠x.b)
    (v : Valid (xs++x::ys)) :
    First (row (xs++x::ys)) (100*(duration xs+x.pad-1)+1) := by
  rw [valid_append,valid_cons] at v
  obtain ⟨_,p,r⟩ := resume xs (x::ys) h v.1
  rw [show 100*(duration xs+x.pad-1)+1=100*duration xs+(100*(x.pad-1)+1) by omega]
  exact r.completes (fire x (program ys) p.lock v.2.1 b)

theorem silent (xs : List Pair) (h : Quiet xs) (v : Valid xs) :
    ¬alarm.eventually (row xs) := by
  obtain ⟨_,p,r⟩ := resume xs [] h v
  rw [List.append_nil] at r
  exact mt r.eventual.mp (Watched.Control.skip p.value)

theorem split (xs : List Pair) (h : ¬Quiet xs) :
    ∃ us x vs, xs=us++x::vs ∧ Quiet us ∧ x.a≠x.b := by
  induction xs with
  | nil => exact False.elim (h (by simp [Quiet]))
  | cons x xs ih =>
    by_cases b : x.a=x.b
    · obtain ⟨us,y,vs,rfl,u,v⟩ := ih (fun a => h ((quiet_cons ..).mpr ⟨b,a⟩))
      exact ⟨x::us,y,vs,rfl,(quiet_cons ..).mpr ⟨b,u⟩,v⟩
    exact ⟨[],x,xs,rfl,by simp [Quiet],b⟩

theorem correct (xs : List Pair) (v : Valid xs) :
    alarm.eventually (row xs) ↔ ¬Quiet xs := by
  refine ⟨fun a h => silent xs h v a,?_⟩
  intro h
  obtain ⟨us,x,vs,rfl,u,b⟩ := split xs h
  exact ⟨_,(first _ _ _ u b v).1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Xor
