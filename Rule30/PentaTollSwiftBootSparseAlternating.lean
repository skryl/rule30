import Rule30.PentaTollSwiftBootSparseGrow
import Rule30.PentaTollSwiftBootSoloAlternating

/-! One bounded finite search at every horizon would suffice for
one all-time alternating two-counter orbit and an aperiodic raw
site-3 column. This conclusion still needs witnesses at arbitrarily
long horizons with a single common budget. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Alternating
open Solo (seen)
open Solo.Transfer
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def install (s : List Nat) := Solo.Down.control.raw false (Counter.tail s)
def radius (n : Nat) := 69537*n
def check (b : Nat) (s : List Nat) (n : Nat) :=
  Solo.Transfer.Valid (Solo.Down.control.trial n false (Counter.tail s)) 0 (Solo.Transfer.word 0 b) n

theorem right (s : List Nat) (i : Int) (l : 220<i) :
    install s i=decide ((i-221).toNat∈s) := by
  rw [install,Solo.Down.control.installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,
    if_neg (by omega),if_neg (by omega)]
  simpa [Counter.tail,Period.read,Preload.zeros] using Sparse.bit Preload.zeros s (i-221).toNat

theorem agree (u v : List Nat) (r : Nat) (h : ∀i,i<r → (i∈u ↔ i∈v)) :
    ∀i : Int,i<221+↑r → install u i=install v i := by
  intro i l
  by_cases a : 220<i
  · rw [right u i a,right v i a,decide_eq_decide.mpr (h _ (by omega))]
  rw [install,install,Solo.Down.control.installed,Solo.Down.control.installed,Attach.encode,
    Attach.encode,Attach.row,Attach.row]
  split
  · rfl
  rw [Loop.row,Loop.row]
  split
  · rfl
  rw [if_pos (by omega),if_pos (by omega)]

theorem test (b n : Nat) (s : List Nat) :
    check b s n ↔ Solo.Transfer.Valid (install s) 0 (Solo.Transfer.word 0 b) n := by
  rw [check,install]
  constructor <;> intro g j l <;> have t := g j l
  · rw [pendingEq _ _ _ _ _ (by omega),Solo.Down.control.finite _ _ _ _ (by omega)] at t
    exact t
  rw [pendingEq _ _ _ _ _ (by omega),Solo.Down.control.finite _ _ _ _ (by omega)]
  exact t

theorem down (b : Nat) : Sparse.Down (check b) := by
  intro s j k l a
  rw [test] at a ⊢
  exact fun i u=>a _ (by omega)

theorem localTest (b : Nat) : Scope (check b) radius := by
  intro n u v h
  have e := upper (agree u v _ h)
  have s (j : Nat) (l : j<n) : Solo.Transfer.send (install u) j=Solo.Transfer.send (install v) j := by
    unfold Solo.Transfer.send Solo.Down.send Solo.Down.low Solo.Down.high Solo.Down.zero late
    rw [e _ _ (by unfold radius;omega),e _ _ (by unfold radius;omega),
      e _ _ (by unfold radius;omega),e _ _ (by unfold radius;omega)]
  have m (j : Nat) (l : j≤n) :
      Solo.Transfer.pending (install u) 0 (Solo.Transfer.word 0 b) j=Solo.Transfer.pending (install v) 0 (Solo.Transfer.word 0 b) j := by
    induction j with
    | zero => simp only [Solo.Transfer.pending]
    | succ j ih => rw [Solo.Transfer.pending,Solo.Transfer.pending,ih (by omega),s _ (by omega)]
  have p (j : Nat) (l : j<n) : seen (install u) (0+j)=seen (install v) (0+j) :=
    e _ _ (by unfold radius;omega)
  rw [test,test]
  constructor <;> intro f j l
  · rw [←m _ (by omega),←p _ l];exact f j l
  rw [m _ (by omega),p _ l];exact f j l

theorem criterion (b k : Nat) :
    (∀n,Finite (check b) radius k n) ↔ ∃s : List Nat,s.length≤k ∧ Solo.Transfer.Infinite (install s) b := by
  rw [(localTest b).one (down b)]
  constructor
  · rintro ⟨s,l,h⟩
    refine ⟨s,l,?_⟩
    intro j
    have g := (test b _ s).mp (h (j+1)) j (by omega)
    rw [Nat.zero_add] at g
    exact g
  rintro ⟨s,l,h⟩
  exact ⟨s,l,fun n=>(test b n s).mpr (h.prefix n)⟩

theorem station (b k : Nat) (e : ∀n,Finite (check b) radius k n) :
    ∃s : List Nat,s.length≤k ∧
      let x := install s
      Solo.Transfer.Infinite x b ∧
      (∀t,∃j,t≤69537*j+348 ∧ run x (69537*j+348) 3=true ∧ run x (69537*(j+1)+348) 3=true) ∧
      ¬Solo.Transfer.Periodic (fun i=>run x i 3) ∧
      ∀n,Solo.Transfer.pending x 0 (Solo.Transfer.word 0 b) (Solo.Transfer.date b n)=
        Solo.Transfer.Alternating.encode
          (Solo.Transfer.Alternating.source b (Solo.Transfer.Alternating.count b n)) := by
  obtain ⟨s,l,g⟩ := (criterion b k).mp e
  have h : Solo.Transfer.Live (install s) := Solo.Transfer.live false _
  exact ⟨s,l,g,g.late h,g.column h,fun _=>Solo.Transfer.Alternating.atZero h (g.prefix _)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Alternating
