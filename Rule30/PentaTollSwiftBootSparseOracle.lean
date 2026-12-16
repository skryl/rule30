import Rule30.PentaTollSwiftBootSparseHeld
import Rule30.PentaTollSwiftBootSparseVote

/-! A conditional finite-query reduction. A known least feasible
number of eastern changes suffices, even without a way of picking
one successful patch. At each horizon the program returns none
or a certified verdict using only finite checks and calls to the
same stationary detector oracle. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable (p : Two.CM.Table) (σ : Two.CM.State) (e : Period)

def active (g : Nat) := (List.range 3).any fun r=>Nine.fixed.openAt (3*g+r)

theorem enabled (g : Nat) :
    active g=true ↔ ∃r,r<3 ∧ Nine.fixed.openAt (3*g+r)=true := by
  simp only [active,List.any_eq_true,List.mem_range]

def test (s : List Nat) (n : Nat) : Bool :=
  let x := install e s
  let w := Triad.beginAt (Triad.instanceFor p σ)
  (List.range n).all fun g=>
    !(active g) || (Hold.sample x g == (Nine.fixed.startBit w g || Nine.fixed.laterBit (voice x) g))

theorem correct (s : List Nat) (n : Nat) : test p σ e s n=true ↔ check p σ e s n := by
  simp only [test,List.all_eq_true,List.mem_range,check,←enabled]
  constructor
  · intro h g u a
    have z := h g u
    simpa [a] using z
  intro h g u
  cases a : active g with
  | false => rfl
  | true => simp [h g u a]

def Least (b : Nat) :=
  (∀n,Finite (check p σ e) radius b n) ∧
    ∀j,j<b → ¬(∀n,Finite (check p σ e) radius j n)

theorem ready (b : Nat) (h : Least p σ e b) :
    Search (check p σ e) radius (test p σ e) b :=
  ⟨localTest _ _ _,down _ _ _,correct _ _ _,h.1,h.2⟩

def ask (b : Nat) (o : List Bool → Bool) (n : Nat) :=
  query (test p σ e) (fun s=>o (Sparse.patch e s)) (radius n) b n

def Answers (o : List Bool → Bool) :=
  ∀w,o w=true ↔ plate.eventually ((Hold.stock e).row w)

theorem valid (o : List Bool → Bool) (d : Answers e o)
    (s : List Nat) (h : ∀j,check p σ e s j) :
    o (Sparse.patch e s)=true ↔ Two.CM.Terminates p σ :=
  (d _).trans (Hold.stationary e (Sparse.patch e s) ((all p σ e s).mp h)).2.1

theorem sound (b : Nat) (h : Least p σ e b) (o : List Bool → Bool) (d : Answers e o)
    (n : Nat) (a : Bool) (v : ask p σ e b o n=some a) :
    a=true ↔ Two.CM.Terminates p σ := by
  obtain ⟨s,_,t,u⟩ := (ready p σ e b h).sound (fun s=>o (Sparse.patch e s)) v
  rw [←u]
  exact valid p σ e o d s t

theorem total (b : Nat) (h : Least p σ e b) (o : List Bool → Bool) (d : Answers e o) :
    ∃m,∀n,m≤n → ∃a,ask p σ e b o n=some a := by
  have t := ready p σ e b h
  by_cases l : Two.CM.Terminates p σ
  · obtain ⟨m,f⟩ := t.settles (fun s=>o (Sparse.patch e s)) true
      (fun s _ g=>(valid p σ e o d s g).mpr l)
    exact ⟨m,fun n u=>⟨true,f n u⟩⟩
  obtain ⟨m,f⟩ := t.settles (fun s=>o (Sparse.patch e s)) false
    (fun s _ g=>Bool.eq_false_iff.mpr (fun x=>l ((valid p σ e o d s g).mp x)))
  exact ⟨m,fun n u=>⟨false,f n u⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
