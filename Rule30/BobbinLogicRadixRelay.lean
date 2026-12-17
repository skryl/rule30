import Rule30.BobbinLogicRadixPatch

/-! In any full orbit on the two leading coordinates, the correction
at its initial port fires once and only once before the return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (Match)
set_option Elab.async false

variable {n : Nat} {b u tags : Tape} {v : Digit → Tape}

theorem avoid (h : Good b) (j : Digit) (m : Nat) (lo : 0<m) (hi : m<25)
    (k : Digit) : act (rep b m) (port j)≠port k := by
  intro e
  have a : act (rep b m) [0,0]=[0,0] := by
    change act (rep b m) ([0,0]++[j])=[0,0]++[k] at e
    rw [Action.extend] at e
    exact List.append_inj_left e (Action.length ..)
  exact Nat.not_le_of_lt hi (Nat.le_of_dvd lo (returns h _ _ _ a))

theorem Patch.once (p : Patch n b v tags u) (h : Good b) (j : Digit)
    (s : Tape) (l : s.length=n) (m : Nat) (a : m<25) :
    act (rep (u++b) (m+1)) (port j++s) =
      act (u++rep b (m+1)) (port j++s) := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    obtain ⟨r,y,z⟩ := p.fixed (port j) s rfl l
    have e := ih (by omega)
    rw [Action.rep.back,Action.append,e,Action.rep.back b (m+1)]
    simp only [Action.append,y,Action.extend (rep b (m+1)) (port j)]
    rw [p.off _ _ (Action.length ..) ((Action.length ..).trans z)
      (fun k _ => avoid h j (m+1) (by omega) a k)]

def Relay (n : Nat) (w : Tape) (v : Digit → Tape) :=
  ∀j s,s.length=n → act (rep w 25) (port j++s)=port j++act (v j) s

theorem relay (h : Good b) (m : ∀j,Match (below (rep b 25) (port j)) (v j)) (n : Nat) :
    ∃w,Match w b ∧ Relay n w v := by
  obtain ⟨u,a⟩ := patch n b v m [0,1,2,3,4]
  refine ⟨u++b,(Branch.matchValid 0).right a.signature _,?_⟩
  intro j s l
  rw [a.once h j s l 24 (by decide)]
  exact a.on j (by decide +revert) s l

theorem Relay.iterate {w : Tape} (p : Relay n w v) (j : Digit)
    (s : Tape) (l : s.length=n) (m : Nat) :
    act (rep w (25*m)) (port j++s)=port j++act (rep (v j) m) s := by
  rw [Action.rep.mul]
  induction m with
  | zero => rw [rep,rep,Action.none,Action.none]
  | succ m ih =>
    rw [Action.rep.back,Action.append,ih,p _ _ ((Action.length ..).trans l),
      Action.rep.back _ m,Action.append]

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
