import Rule30.CompassClassException

/-!
Two independently chosen levels. Matching levels cancel, one
at a time, at every positive scale reachable by multiplication.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad
namespace Recipe
variable {T : Table} (R : Recipe T) {M : Nat}

def lift (M : Nat) (w : Word) := w.flatMap (R.code M)

theorem safeLift (M : Nat) (w : Word) : Clear (R.lift M w) := by
  intro k
  obtain ⟨i,_,f⟩ := List.mem_flatMap.mp k
  exact R.safeCode _ _ f

theorem liftAt (h : R.ActiveAt M) (s : P) (w : Word) :
    Triad.finish (R.scale M) (R.base+s) (R.lift M w)=R.base+s ∧
    out (R.scale M) (R.base+s) (R.lift M w)=w.map (s+·) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [lift,List.flatMap_cons,finishJoin,outJoin,(R.emits h s i).1,(R.emits h s i).2]
    exact ⟨ih.1,congrArg (List.cons (s+i)) ih.2⟩

def X : Nat → Nat → Word
  | M, 0 => R.gap M R.base (R.base+R.shift)
  | M, n+1 => R.lift M (X (M*R.k) n)

def Y : Nat → Nat → Word
  | _, 0 => [R.b]
  | M, n+1 => R.lift M (Y (M*R.k) n)

theorem has (M n : Nat) : R.b∈R.Y M n := by
  induction n generalizing M with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [Y,lift,List.mem_flatMap]
    exact ⟨R.b,ih _,R.contains _ _⟩

def words (M n m : Nat) := R.X M n++R.Y M m
def config (M n m : Nat) : State := (R.base,stretch M (R.words M n m))

theorem clearWords (M n m : Nat) : Clear (R.words M n m) := by
  rw [words,joined]
  constructor
  · cases n with
    | zero => exact R.blank _ _ _
    | succ n => exact R.safeLift _ _
  cases m with
  | zero => exact one.mpr ⟨R.live.2.1,Triad.blank⟩
  | succ m => exact R.safeLift _ _

theorem clearConfig (h : R.ActiveAt M) (n m : Nat) : Clear (R.config M n m).2 :=
  (safe (R.positive h)).mpr (R.clearWords _ _ _)

theorem collapse (h : R.ActiveAt M) (n m : Nat) :
    Triad.step T (R.config M n m)=
    (Triad.finish (R.scale M) R.base (R.words M n m),
      stretch (M*R.k) (out (R.scale M) R.base (R.words M n m))) := by
  obtain ⟨x,y⟩ := group R.live R.empty R.output h.2 (R.clearWords M n m) R.base
  exact Prod.ext x y

theorem remove (h : R.ActiveAt M) (n m : Nat) :
    Triad.step T (R.config M (n+1) (m+1))=R.config (M*R.k) n m := by
  have eq : R.words M (n+1) (m+1)=R.lift M (R.words (M*R.k) n m) := by
    simp only [words,X,Y,lift,List.flatMap_append]
  have k := R.liftAt h 0 (R.words (M*R.k) n m)
  simp [addZero,zeroAdd] at k
  rw [R.collapse h,eq,k.1,k.2]
  rfl

theorem openLeft (h : R.ActiveAt M) (m : Nat) :
    (Triad.step T (R.config M 0 m)).2=
      stretch (M*R.k) (out (R.scale M) (R.base+R.shift) (R.Y M m)) := by
  have f := R.reach h R.base (R.base+R.shift) 0
  rw [addZero,addZero] at f
  rw [R.collapse h,words,X,outJoin,f,R.lost,List.nil_append]

theorem markedRight (h : R.ActiveAt M) (m : Nat) :
    (2:P)∈(Triad.step T (R.config M 0 (m+1))).2 := by
  rw [R.openLeft h,Y,(R.liftAt h R.shift _).2]
  have k : (2:P)∈(R.Y (M*R.k) m).map (R.shift+·) :=
    List.mem_map.mpr ⟨R.b,R.has _ _,markShift _⟩
  exact List.mem_flatMap.mpr ⟨2,k,List.mem_replicate.mpr ⟨Nat.ne_of_gt (R.positive (R.later h)),rfl⟩⟩

theorem quietRight (h : R.ActiveAt M) :
    (Triad.step T (Triad.step T (R.config M 0 0))).2=[] := by
  have e : (R.base+R.shift)+R.r=R.a := target _ _ _
  have z := R.openLeft h 0
  rw [Y,out,R.outputAt,e,out,List.append_nil] at z
  apply vanish R.empty
  rw [z]
  intro i hi
  obtain ⟨j,v,f⟩ := List.mem_flatMap.mp hi
  rw [List.mem_singleton] at v
  exact (List.mem_replicate.mp f).2.trans v



theorem cleanNext (h : R.ActiveAt M) : Clear (Triad.step T (R.config M 0 0)).2 := by
  have e : (R.base+R.shift)+R.r=R.a := target _ _ _
  rw [R.openLeft h,Y,out,R.outputAt,e,out,List.append_nil]
  exact (safe (R.positive (R.later h))).mpr (one.mpr ⟨R.live.1,Triad.blank⟩)

theorem mismatch (h : R.ActiveAt M) {n m : Nat} (v : n<m) :
    First T (R.config M n m) (n+1) := by
  induction n generalizing M m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => exact ⟨R.clearConfig h _ _,R.markedRight h _⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [First,R.remove h]
      exact ⟨R.clearConfig h _ _,ih (R.later h) (by omega)⟩

theorem tied (h : R.ActiveAt M) (n j : Nat) : ¬First T (R.config M n n) j := by
  induction n generalizing M j with
  | zero =>
    cases j with
    | zero => exact R.clearConfig h _ _
    | succ j =>
      rw [First]
      rintro ⟨_,f⟩
      cases j with
      | zero => exact R.cleanNext h f
      | succ j =>
        rw [First] at f
        exact f.2.nonempty (R.quietRight h)
  | succ n ih =>
    cases j with
    | zero => exact R.clearConfig h _ _
    | succ j =>
      rw [First,R.remove h]
      exact fun f => ih (R.later h) _ f.2

end Recipe

end Rule30.Rotor.Front.Pair.Compass.Class
