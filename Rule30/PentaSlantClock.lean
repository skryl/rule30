import Rule30.PentaSlantAlarm

/-! The changing delay is measured directly by the first failed
period-17 comparison on a seam. Original visits and writes finish
before the first such read. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

def command (x : Bool) (i : Nat) := 34*i+startPhase x
def written (x : Bool) (i : Nat) := 34*i+if x then 9 else 26
def release (u : Word) := crossing u+9
def broken (z : Row) (j : Int) (t : Nat) :=
  run z t (j+↑t)≠lane false t 0 ∧ ∀s<t,run z s (j+↑s)=lane false s 0
def gate (k : Nat) (u v : Word) := laneAt k u v+8280

theorem event (k : Nat) (u : Word) (b : Bool) (v : Word) (t : Nat) :
    broken (slot k u b v) (gate k u v) t ↔ t=release u := by
  have d (s : Nat) (l : s≤release u) :
      run (slot k u b v) s (gate k u v+↑s)≠lane false s 0 ↔ s=release u := by
    have e := departure k u (b::v) s l
    rw [List.length_append,List.length_cons,show position k (u.length+(v.length+1)) u.length=
      gate k u v by unfold gate laneAt position;rw [show u.length+1+v.length=
        u.length+(v.length+1) by omega];omega] at e
    exact e
  constructor
  · rintro ⟨a,e⟩
    have r : t≤release u := Nat.le_of_not_gt (fun h => ((d _ (Nat.le_refl _)).mpr rfl) (e _ h))
    exact (d t r).mp a
  rintro rfl
  refine ⟨(d _ (Nat.le_refl _)).mpr rfl,?_⟩
  intro s e
  exact Classical.byContradiction (fun g => (Nat.ne_of_lt e) ((d s (Nat.le_of_lt e)).mp g))

theorem separate (x : Bool) (i n : Nat) (l : i<n) (u : Word)
    (d : (lead n).length≤u.length) :
    command x i<written x i ∧ written x i<34*(i+1) ∧
      34*(i+1)≤34*n ∧ 34*n<release u := by
  rw [lead,List.length_replicate] at d
  cases x <;> simp [command,written,startPhase,release,crossing] <;> omega

theorem next (u v : Word) (b : Bool) : release u<release (u++b::v) := by
  rw [release,release,crossing,crossing,List.length_append,List.count_append,List.length_cons]
  omega

theorem initialPhase (x : Bool) (i : Nat) : command x i%17=startPhase x := by
  cases x <;> simp [command,startPhase] <;> omega

theorem laterPhase (x : Bool) (i : Nat) (u : Word) :
    written x i%17=issue x ∧ release u%17=issue x := by
  cases x <;> simp [written,issue,release,crossing] <;> omega

def change (z : Row) (s : Nat) (j : Int) : Row :=
  fun i => if i=j then !(run z s i) else run z s i

theorem invert (z : Row) (s : Nat) (j : Int) (t : Nat) (l : s≤t) :
    Rightmost (run (change z s (j+↑s)) (t-s)) (run z t) (j+↑t) := by
  have h : Rightmost (change z s (j+↑s)) (run z s) (j+↑s) := by
    constructor
    · simp [change]
    intro i g;rw [change,if_neg (by omega)]
  have e := h.after (t-s)
  rwa [←run_add,Nat.add_sub_of_le l,show j+↑s+↑(t-s)=j+↑t by omega] at e

theorem edit (k : Nat) (u : Word) (x b : Bool) (v : Word)
    (s t : Nat) (l : s≤t) (a : t<crossing u+48) (h : t%17=issue x) :
    let z := slot k u (polarity x b) v
    let r := run (change z s (pinAt k u x v s)) (t-s)
    r (pinAt k u x v t)=(!b) ∧ r (site k u v t+↑(tag x))=b := by
  have e := invert (slot k u (polarity x b) v) s (laneAt k u v+↑(digit x)) t l
  rw [show laneAt k u v+↑(digit x)+↑s=pinAt k u x v s by unfold pinAt site;omega,
    show laneAt k u v+↑(digit x)+↑t=pinAt k u x v t by unfold pinAt site;omega] at e
  obtain ⟨_,g,f,_⟩ := issued k u x b v t a h
  dsimp only
  constructor
  · have d := e.1
    rw [f] at d
    cases b <;> simp_all only [Bool.not_false,Bool.not_true,Ne,Bool.not_eq_false,Bool.not_eq_true]
  rw [e.2 _ (by unfold pinAt;cases x <;> simp [tag,digit] <;> omega)]
  exact g

end Rule30.Penta.Slant
