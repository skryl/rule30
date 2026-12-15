import Rule30.CompassBellApertureSevenMirror

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan

variable {s : Row} {L R d : Nat} {x : Line}

theorem Mirror.track (g : Mirror s L R d x)
    (m : Nat) (q : ∀ i<m,¬alarm.fires (run s i)) :
    ∃ n y,m≤n ∧
      table.Clear (table.state 0 (frame L R d x)) n (table.state 0 (frame L R (d+m) y)) ∧
      Mirror (run s m) L R (d+m) y := by
  induction m with
  | zero => exact ⟨0,x,Nat.le_refl _,.nil _,g⟩
  | succ m ih =>
    obtain ⟨n,y,u,p,h⟩ := ih (fun i l => q i (by omega))
    have b (i : Nat) (_ : i<width L R (d+m)) :
        Scan.probe scheme (Edge.phase (d+m)) y i=false :=
      Bool.eq_false_iff.mpr (fun e => q m (by omega) ((h.test i).mp e).2)
    obtain ⟨k,v,f⟩ := refreshBy scheme (room L R (d+m)) b h.next.appended
    refine ⟨n+k,_,by omega,?_,h.next⟩
    rw [show d+(m+1)=d+m+1 by omega,frame,frame,Edge.later,growth]
    exact p.add f

theorem Mirror.marked (g : Mirror s L R d x)
    {m : Nat} (q : ∀ i<m,¬alarm.fires (run s i)) (u : alarm.fires (run s m)) :
    table.reach 0 (frame L R d x) := by
  obtain ⟨_,y,_,p,h⟩ := g.track m q
  exact p.push (foundBy scheme (room L R (d+m)) (i:=d+m+L+1) (by unfold width;omega)
    ((h.test _).mpr ⟨rfl,u⟩))

theorem Mirror.exact (g : Mirror s L R d x) :
    alarm.eventually s ↔ table.reach 0 (frame L R d x) := by
  constructor
  · rintro ⟨m,p⟩
    apply Classical.byContradiction
    intro no
    have quiet (k : Nat) : ¬alarm.fires (run s k) := by
      induction k using Nat.strongRecOn with
      | ind k ih => exact fun e => no (g.marked ih e)
    exact quiet m p
  rintro ⟨i,a⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨n,y,l,p,h⟩ := g.track (i+1) (fun k _ u => no ⟨k,u⟩)
  exact p.avoid (by omega : i<n) a

theorem Mirror.forever (g : Mirror s L R d x) (q : ¬alarm.eventually s) (m : Nat) :
    ¬CTS.halted (iterateSource CTS.next (table.state 0 (frame L R d x)) m) := by
  obtain ⟨r,y,l,p,_⟩ := g.track m (fun i _ v => q ⟨i,v⟩)
  intro empty
  have after (j : Nat) :
      CTS.halted (iterateSource CTS.next (table.state 0 (frame L R d x)) (m+j)) := by
    induction j with
    | zero => exact empty
    | succ j ih =>
      have e (i : Nat) (c : CTS.Config table.program) :
          iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
        induction i generalizing c with
        | zero => rfl
        | succ i hi => exact hi (CTS.next c)
      rw [←Nat.add_assoc,e]
      unfold CTS.halted at ih ⊢
      rw [CTS.next,ih]
      exact ih
  have z := after (r-m)
  rw [Nat.add_sub_of_le l] at z
  have e := p.arrive 0
  rw [Nat.add_zero] at e
  rw [e] at z
  change table.encode (frame L R (d+m) y)=[] at z
  simp [frame,Scan.board,Scan.first,Tag.Table.encode,Tag.Table.token] at z

end Rule30.Watched.Control.Seven.Edge.Anchor
