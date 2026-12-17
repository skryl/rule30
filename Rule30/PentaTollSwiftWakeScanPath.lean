import Rule30.PentaTollSwiftWakeScan

/-!
The observation site is a function of the date alone. In epoch e
it alternates between two neighbors for 2m+2 ticks, where m is the
integer part of (e-3)/4. On all other dates it stays in the blank
east. A report is just one high bit. The observation site jumps
between these parts of the path.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 1900000

def radius (e : Nat) := (e-3)/4
def start (e : Nat) := 2^e
def duration (e : Nat) := 2*radius e+2
def site (e : Nat) : Int := ↑(start e)-↑(2*radius e:Nat)
def watch (t : Nat) : Int :=
  let e := t.log2
  if 3≤e ∧ t<start e+duration e then site e+↑((t-start e)%2:Nat)
  else ↑t+4
def fires (x : Row) (t : Nat) := run x t (watch t)=true

variable {x : Row} {e u : Nat}

theorem size (e : Nat) : e<start e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e=0
    · rw [h];decide
    rw [start,Nat.pow_succ]
    unfold start at ih
    omega

theorem short (a : 3≤e) : duration e≤start e := by
  have h := size e
  unfold duration radius
  omega

theorem epoch (a : 3≤e) (b : u<duration e) : (start e+u).log2=e := by
  have s := size e
  have z := short a
  have p : start e+u≠0 := by omega
  have l := (Nat.le_log2 p).mpr (show 2^e≤start e+u by unfold start;omega)
  have r := (Nat.log2_lt p).mpr
    (show start e+u<2^(e+1) by rw [Nat.pow_succ];unfold start at *;omega)
  omega

theorem alternating (a : 3≤e) (b : u<duration e) :
    watch (start e+u)=site e+↑(u%2:Nat) := by
  simp only [watch,epoch a b,if_pos (show 3≤e ∧ start e+u<start e+duration e from
    ⟨a,by omega⟩),Nat.add_sub_cancel_left]

theorem guarded (h : Clear x 3) (t : Nat) (g : fires x t) :
    ∃ e u,3≤e ∧ u<duration e ∧ t=start e+u := by
  unfold fires watch at g
  dsimp only at g
  split at g
  next v =>
    have a := v.1
    have p : t≠0 := by have := Nat.log2_le_self t;omega
    have r : start t.log2≤t := Nat.log2_self_le p
    exact ⟨t.log2,t-start t.log2,a,by have := v.2;omega,by omega⟩
  have d := clearAfter h t (↑t+4) (by omega)
  rw [g] at d
  contradiction

theorem seen (a : 3≤e) (x : Row) :
    (∃ u,u<duration e ∧ fires x (start e+u)) ↔
      ¬Block (run x (start e)) (site e) (2*radius e) := by
  constructor
  · rintro ⟨u,b,g⟩ h
    rw [fires,alternating a b,run_add] at g
    have f := h.silent u b
    rw [g] at f
    contradiction
  intro v
  obtain ⟨u,l,b⟩ := report v
  exact ⟨u,l,by rw [fires,alternating a l,run_add];exact b⟩

theorem reset (h : Mark x) (a : 3≤e) (i : Int) (v : -(↑(4*radius e:Nat):Int)≤i) :
    run x (start e) (i+↑(start e))=x i := by
  have g := restore h (e-2)
  rw [length,Nat.sub_add_cancel (by omega)] at g
  exact g i (by unfold radius at v;omega)

theorem interval (h : Mark x) (a : 3≤e) :
    Block (run x (start e)) (site e) (2*radius e) ↔
      ∀ i,-(↑(4*radius e:Nat):Int)≤i → i≤2 → x i=false := by
  constructor
  · intro g i l r
    rw [←reset h a i l]
    exact g _ (by unfold site;omega) (by unfold site;omega)
  intro f j l r
  unfold site at l r
  have v : -(↑(4*radius e:Nat):Int)≤j-↑(start e) := by omega
  have p := reset h a _ v
  rw [Int.sub_add_cancel] at p
  exact p.trans (f _ v (by omega))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
