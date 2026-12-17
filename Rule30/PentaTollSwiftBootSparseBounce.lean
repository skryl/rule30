import Rule30.PentaTollSwiftBootSparseSearch
import Rule30.PentaTollSwiftBootSoloBounceReports

/-! Simultaneous sparse patches for two initial values of X.
The finite search uses a common patch, a fixed budget and a
candidate-dependent cutoff. Success at all horizons is equivalent
to a single finite patch supporting both infinite orbits. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Reversing
open Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def seed (a : Bool) := Solo.Transfer.word (if a then 0 else 1) 0
def install (s : List Nat) (a : Bool) := Solo.Bounce.board (Counter.tail s) a
def check (s : List Nat) (n : Nat) :=
  ∀a,Valid (Solo.Bounce.trial true a (Counter.tail s) (if a then n+2 else n)) 0 (seed a) (if a then n+2 else n)
def law (s : List Nat) :=
  ∀a n,Valid (traceOn true a (Counter.tail s)) 0 (seed a) n

theorem test (s : List Nat) (n : Nat) :
    check s n ↔ ∀a,Valid (traceOn true a (Counter.tail s)) 0 (seed a) (if a then n+2 else n) := by
  simp only [check,Solo.Bounce.test]

theorem down : Sparse.Down check := by
  intro s j k l h
  rw [test] at h ⊢
  intro a i r
  exact h a i (by cases a <;> simp at * <;> omega)

theorem right (s : List Nat) (a : Bool) (i : Int) (l : 220<i) :
    install s a i=decide ((i-221).toNat∈s) := by
  rw [install,Solo.Bounce.board,(Solo.Bounce.station true).installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,
    if_neg (by omega),if_neg (by omega)]
  simpa [Counter.tail,Period.read,Preload.zeros] using Sparse.bit Preload.zeros s (i-221).toNat

theorem agree (u v : List Nat) (a : Bool) (r : Nat) (h : ∀i,i<r → (i∈u ↔ i∈v)) :
    ∀i : Int,i<221+↑r → install u a i=install v a i := by
  intro i l
  by_cases e : 220<i
  · rw [right u a i e,right v a i e,decide_eq_decide.mpr (h _ (by omega))]
  rw [install,install,Solo.Bounce.board,Solo.Bounce.board,(Solo.Bounce.station true).installed,(Solo.Bounce.station true).installed,Attach.encode,
    Attach.encode,Attach.row,Attach.row]
  split
  · rfl
  rw [Loop.row,Loop.row]
  split
  · rfl
  rw [if_pos (by omega),if_pos (by omega)]

def cut (n : Nat) (s : List Nat) (a : Bool) :=
  (Reach.quick (install s a) (69537*((if a then n+2 else n)-1)) 220-220).toNat
def reach (n : Nat) (s : List Nat) := max (cut n s true) (cut n s false)

theorem limit (n : Nat) (s : List Nat) : reach n s≤69537*(n+1) := by
  have f (a : Bool) : cut n s a≤69537*(n+1) := by
    have := Reach.bounds (install s a) (69537*((if a then n+2 else n)-1)) 220
    have := (Reach.tight (install s a) (69537*((if a then n+2 else n)-1)) 220).2
    unfold cut
    have cap : (if a then n+2 else n)-1≤n+1 := by split <;> omega
    omega
  have u := f true
  have v := f false
  unfold reach
  omega

variable {u v : List Nat} {n : Nat}

theorem adapt (h : ∀i,i<reach n u → (i∈u ↔ i∈v)) : check u n ↔ check v n := by
  rw [test,test]
  apply forall_congr'
  intro a
  have l : cut n u a≤reach n u := by cases a <;> unfold reach <;> omega
  have f : ∀i,i≤Reach.quick (install u a) (69537*((if a then n+2 else n)-1)) 220 →
      install u a i=install v a i := by
    intro i r
    exact agree u v a _ h i (by unfold cut at l;omega)
  have z := Reach.screens (Int.le_refl 220) f
  apply Solo.Bounce.agree (Solo.Bounce.live _ _ _) (Solo.Bounce.live _ _ _)
  intro i r
  exact congrArg (Solo.Bounce.input true) (z.2.2 (69537*i) (by omega) 220 (Int.le_refl _))

theorem localTest : Sparse.Local check := by
  intro n
  exact ⟨69537*(n+1),fun _ _ h=>adapt (fun _ l=>h _ (Nat.lt_of_lt_of_le l (limit _ _)))⟩

def pass (s : List Nat) (n : Nat) :=
  [false,true].all fun a=>
    let m := if a then n+2 else n
    let x := Solo.Bounce.trial true a (Counter.tail s) m
    (List.range m).all fun i=>decide ((pending x 0 (seed a) i).head?=some (x.pickup (0+i)))

theorem verdict (s : List Nat) (n : Nat) : pass s n=true ↔ check s n := by
  simp [pass,check,Valid,Bool.forall_bool]

def tree : Tree.Model where
  pass := pass
  reach := reach
  down := by
    intro s i j l h
    exact (verdict _ _).mpr (down s i j l ((verdict _ _).mp h))
  adapt := by
    intro n s t h
    rw [verdict,verdict]
    exact adapt h

theorem criterion (s : List Nat) : (∀n,check s n) ↔ law s := by
  simp only [test]
  constructor
  · intro h a n i l
    exact h n a i (by split <;> omega)
  exact fun h _ _=>h _ _

theorem search (k : Nat) :
    (∀n,tree.examine n k 0 []=true) ↔ ∃s : List Nat,s.length≤k ∧ law s := by
  rw [tree.equivalent _ localTest verdict]
  simp only [criterion]

theorem shared {s : List Nat} (g : check s 7) : Shared (Counter.tail s) :=
  ⟨g true,g false⟩

theorem allTime (k : Nat) (g : ∀n,tree.examine n k 0 []=true) :
    ∃s : List Nat,s.length≤k ∧ law s ∧
      (∀t,∃u,t≤u ∧ Pulse.close (run (install s true) 344) u) ∧
      ¬Solo.Transfer.Periodic (fun i=>run (install s true) i 3) := by
  obtain ⟨s,l,h⟩ := (search k).mp g
  have f : Solo.Bounce.Infinite (traceOn true true (Counter.tail s)) 0 := h true
  exact ⟨s,l,h,f.late,f.column⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Reversing
