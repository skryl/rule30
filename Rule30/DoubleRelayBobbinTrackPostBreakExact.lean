import Rule30.DoubleRelayBobbinTrackPostBreakAlarm

/-! At an aligned observation post, the first occurrence of the
literal mark is exactly the arrival of the front. There is no
earlier accidental match during the last ten ticks of a hop. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (wall Held)
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
set_option Elab.async false

/-- At most seven cells from the eastern continuation may
enter a full 11-cell test window just before a hop. Discard them. -/
def known (r : Nat) := 11-(r-3)

def localWord (j : Fin 3) (r : Fin 11) :=
  walk (word wall (-3*↑(j.val+1:Nat)-11-↑r.val) (known r.val+2*r.val)) r.val % 2^known r.val

theorem exclusion : ∀(j : Fin 3) (r : Fin 11),
    localWord j r≠158%2^known r.val := by decide +kernel

variable {x : Row} {y : Nat → Row} {m a i : Int} {k s t : Nat}

theorem approach (h : Held x m) (p : 0<k) (r : Nat) (l : r<11) :
    ¬(mark (m-3*↑k)).fires (run x r) := by
  intro f
  by_cases b : k≥4
  · apply quiet m (m-3*↑k) r
    intro j
    have u := f j
    have v : j.val<11 := j.isLt
    change run x r (m-3*↑k-11+↑j.val)=_ at u
    have g : run x r (m-3*↑k-11+↑j.val)=run (stock m) r (m-3*↑k-11+↑j.val) :=
      light_cone fun z _ e => (arrive .. |>.mp h).1 z (by omega)
    rw [g] at u
    exact u
  let j : Fin 3 := ⟨k-1,by omega⟩
  let v : Fin 11 := ⟨r,l⟩
  have z := Cable.Dual.Guard.crop (run x r) (m-3*↑k-11)
    (n:=known r) (w:=11) (by unfold known;omega)
  have g : word x (m-3*↑k-11-↑r) (known r+2*r) =
      word wall (-3*↑k-11-↑r) (known r+2*r) := by
    apply Cable.Ferry.matchWord
    intro i c e
    rw [h _ (by unfold known at e;omega),Cable.Ferry.medium]
    exact congrArg wall (by omega)
  rw [packed f,show m-3*↑k-11=(m-3*↑k-11-↑r)+↑r by omega,
    Cable.Dual.Guard.move _ _ _ (w:=known r+2*r) (by omega),g] at z
  apply exclusion j v
  unfold localWord
  rw [show j.val+1=k by dsimp [j];omega]
  exact z.symm

theorem West.cone (g : West y a) (s : Nat) (u : i+↑t<a) :
    y (s+t) i=run (y s) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,g _ _ (by omega),run,Rule30.step,Rule30.step,
      ih (by omega),ih (by omega),ih (by omega)]

theorem not_yet (g : West y a) (f : ∀j,Held (y (s+11*j)) (m-3*↑j))
    (l : m-3*↑k+10≤a) (u : t<11*k) : ¬(mark (m-3*↑k)).fires (y (s+t)) := by
  intro h
  let j := t/11
  let r := t%11
  have b : r<11 := by unfold r;omega
  have e : t=11*j+r := by unfold r j;omega
  have z := approach (f j) (k:=k-j) (by omega) r b
  rw [show m-3*↑j-3*↑(k-j:Nat)=m-3*↑k by omega] at z
  apply z
  intro v
  have w : v.val<11 := v.isLt
  have p := h v
  change y (s+t) (m-3*↑k-11+↑v.val)=_ at p
  rw [e,←Nat.add_assoc,g.cone _ (by omega)] at p
  exact p

theorem precise (h : Held x m) (k t : Nat) (l : t≤11*k) :
    (mark (m-3*↑k)).fires (run x t) ↔ t=11*k := by
  constructor
  · intro f
    by_cases e : t=11*k
    · exact e
    have g : West (run x) (m+10) := fun _ _ _ => rfl
    exact False.elim (not_yet (s:=0) (k:=k) (t:=t) g
      (fun j => by rw [Nat.zero_add];exact (h.forever j).1)
      (by omega) (by omega) (by rwa [Nat.zero_add]))
  rintro rfl
  exact ahead h k (by omega)

theorem seed_exact (k : Nat) (l : t≤440*k) :
    (mark 0).fires (run (seed k true) t) ↔ t=440*k := by
  have g := precise (held k) (40*k) t (by omega)
  rwa [show (↑(120*k:Nat):Int)-3*↑(40*k:Nat)=0 by omega,show 11*(40*k)=440*k by omega] at g

theorem station_exact {r : Requests} {f : Nat} (z : r (440*f)=true)
    (l : ∀j,j<f → r (440*j)=false) (m : Int) (d : 4≤k) (b : t≤440*f+11*k) :
    (mark (m-3*↑k)).fires (station m r t) ↔ t=440*f+11*k := by
  constructor
  · intro h
    by_cases g : t<440*f
    · rw [before (fun j e => l j (by omega))] at h
      exact False.elim (quiet _ _ _ h)
    have fwd : ∀j,Held (station m r (440*f+11*j)) (m-3*↑j) := by
      intro j
      cases j with
      | zero => simpa using start z l m
      | succ j =>
        rw [show 440*f+11*(j+1)=440*f+11+11*j by omega,
          show m-3*↑(j+1:Nat)=m-3-3*↑j by omega]
        exact (west m r).travels (by omega) (launched z l m) j
    by_cases p : t=440*f+11*k
    · exact p
    have n := not_yet (k:=k) (t:=t-440*f) (west m r) fwd (by omega) (by omega)
    rw [show 440*f+(t-440*f)=t by omega] at n
    exact False.elim (n h)
  rintro rfl
  exact crossed z l m k

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
