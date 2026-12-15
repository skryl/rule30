import Rule30.DoubleRelaySplitRead

/-!
One new bit anywhere on a shorter countdown path. The old head
is still present. The replacement can occur between instructions
and yields ordinary full counter configurations on all subsequent
passages, with the same Y. We also intervene at the actual output
of the first Boolean gate.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split

def edit (x : Row) (s t : Nat) := Recurrent.toggle (run x t) (line s-t)

variable {x : Row} {r s y t : Nat}

theorem Phase.insert (h : Phase x r y t) (lt : s<r) (ok : 2*t≤512*s+512*y) :
    Phase (Recurrent.toggle x (line s-t)) s y t := by
  constructor
  · intro j hj
    rw [Recurrent.toggle,if_neg (by omega),h.west _ (by unfold line at *;omega)]
  rw [Recurrent.toggle,if_pos rfl,h.blank _ (by unfold line;omega) (by unfold line;omega)]
  rfl

theorem Ready.insert (h : Ready x r y) (lt : s<r) (ok : 2*t≤512*s+512*y) :
    Phase (edit x s t) s y t :=
  (h.phase t (by omega)).insert lt ok

theorem Ready.shorten (h : Ready x r y) (lt : s<r) : Ready (Recurrent.toggle x (line s)) s y := by
  have v := h.insert (t:=0) lt (by omega)
  simpa [edit,run] using v.checkpoint 0 (by omega) (by omega) (by omega)

theorem reroute (r y s t : Nat) (lt : s<r) (a : t≤512*s) (b : t≤512*y) :
    alarm.eventually (edit (seed r y) s t) ↔ s<y :=
  ((setup r y).insert lt (by omega)).iff (by omega) b

theorem retimed (r y s t : Nat) (lt : s<r) (u : s<y) (a : t≤512*s+7) :
    First (edit (seed r y) s t) (512*s+7-t) :=
  ((setup r y).insert lt (by omega)).strict u a

theorem resume (r y s t i k : Nat) (lt : s<r) (lo : t≤512*i) (a : i≤s) (b : i≤y)
    (u : 512*s≤k) (v : 512*y+1≤k) :
    let z := run (edit (seed r y) s t) (512*i-t)
    sim.Rel (start (s-i) (y-i)) z ∧ sim.Rel (exit (s-i) (y-i)) (run z 1) ∧
    inspect z k=start (s-i) (y-i) ∧ inspect (run z 1) k=exit (s-i) (y-i) := by
  have h := ((setup r y).insert lt (by omega)).checkpoint i lo a b
  exact ⟨Accepted.opening h,Accepted.branch h,h.read (by omega) (by omega)⟩

theorem force (h : Ready x (r+1) (y+1)) :
    run x 1 19=false ∧ First (Recurrent.toggle (run x 1) 19) 6 :=
  ⟨h.gates.2.2.1,(h.insert (s:=0) (t:=1) (by omega) (by omega)).strict (by omega) (by omega)⟩

theorem defer (h : Ready x 0 (y+1)) :
    run x 1 19=true ∧ First (Recurrent.toggle (run x 1) 19) 7 := by
  have e : ∀ j, 2≤j → j≤20 → Recurrent.toggle (run x 1) 19 j=seed 0 1 j := by
    intro j lo hi
    rw [Recurrent.toggle]
    by_cases a : j=20
    · subst j
      rw [if_neg (by decide),h.gates.2.2.2.1,(setup 0 1).xZero]
      rfl
    rw [(setup 0 1).blank _ (by omega) (by unfold line;omega)]
    split
    · subst j
      rw [h.gates.2.2.1]
      rfl
    rw [(h.front 1 (by omega)).2 _ (by omega) (by unfold line;omega)]
  have g (n : Nat) (le : n≤7) (i : Fin alarm.pattern.length) :
      run (Recurrent.toggle (run x 1) 19) n (alarm.start+i.val)=run (seed 0 1) n (alarm.start+i.val) := by
    have hi : i.val<5 := i.isLt
    rw [show alarm.start=9 by rfl]
    exact light_cone (fun j _ _ => e j (by omega) (by omega))
  have v := timing 0 1 (by omega)
  refine ⟨h.gates.2.2.1,fun i => (g 7 (by omega) i).trans (v.1 i),?_⟩
  intro n lt f
  exact v.2 n lt (fun i => (g _ (by omega) i).symm.trans (f i))

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
