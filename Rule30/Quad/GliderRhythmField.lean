import Rule30.Quad.GliderRhythmGate

/-! A terminal block turns the five-bit delay marker into a full
handover pulse. The input records and terminal block wait on a
shared clock for either of the two possible entrance times. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler

def tile (r : Nat) :=
  evolve (join 1 1236 block (evolve (Hidden.code false) 13)) (r%46)

set_option maxRecDepth 12000 in
private theorem tileCheck (r : Fin 46) :
    agree 2 (tile r.val) (rail (5+r.val))=true ∧
    agree 1236 (update 1 (join 1 1236 (tile r.val) (rail (13+r.val))))
      (tile (r.val+1))=true := by
  decide +revert +kernel

variable {j : Int} {x : Row} {r p t : Nat} {w : List Bool} {q : Bool}

theorem seam (h : Has x j 1236 (tile r)) : Has x j 2 (rail (5+r)) := by
  apply h.replace (by decide)
  have a := (tileCheck ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod] using a

theorem tick (h : Has x j 1236 (tile r)) (e : Has x (j+1236) 2 (rail (13+r))) :
    Has (frame x 1) j 1236 (tile (r+1)) := by
  apply (after (h.append e) 1 (m:=1236) (by decide)).replace (Nat.le_refl _)
  have a := (tileCheck ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using a

def Stored (x : Row) (j : Int) (r : Nat) : List Bool → Prop
  | [] => True
  | b::l => Has x j 2524 (Delay.tile b r) ∧ Stored x (j+2524) r l

def Field (x : Row) (j : Int) (r : Nat) (w : List Bool) :=
  Has x j 1236 (tile r) ∧ Stored x (j+1236) r w

def edge (j : Int) (w : List Bool) := j+1236+2524*↑w.length

theorem Stored.next (h : Stored x j r w)
    (e : Has x (j+2524*↑w.length) 2 (rail (13+r))) :
    Has x j 2 (rail (13+r)) ∧ Stored (frame x 1) j (r+1) w := by
  induction w generalizing j with
  | nil =>
    rw [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at e
    exact ⟨e,True.intro⟩
  | cons b l ih =>
    rw [Stored] at h
    rw [List.length_cons,show j+2524*↑(l.length+1:Nat)=j+2524+2524*↑l.length by omega] at e
    obtain ⟨a,n⟩ := ih h.2 e
    exact ⟨Delay.seam h.1,Delay.move h.1 a,n⟩

theorem Field.next (h : Field x j r w) (e : Has x (edge j w) 2 (rail (13+r))) :
    Field (frame x 1) j (r+1) w := by
  obtain ⟨a,n⟩ := h.2.next e
  exact ⟨tick h.1 a,n⟩

theorem Stored.cycle (h : Stored x j r w) (a : r%46=0) : Stored x j 0 w := by
  induction w generalizing j with
  | nil => trivial
  | cons b l ih =>
    rw [Stored] at h
    exact ⟨by rw [show Delay.tile b 0=Delay.tile b r by unfold Delay.tile;rw [a]];exact h.1,ih h.2⟩

theorem Field.wait (h : Field x j r w) (e : Quiet x (edge j w) (13+r) t) :
    Quiet x j (5+r) t ∧ Field (frame x t) j (r+t) w := by
  have atTime (s : Nat) (le : s≤t) : Field (frame x s) j (r+s) w := by
    induction s with
    | zero => rwa [origin,Nat.add_zero]
    | succ s ih =>
      rw [add,←Nat.add_assoc]
      exact (ih (by omega)).next (by rw [←Nat.add_assoc];exact e _ (by omega))
  refine ⟨?_,atTime t (Nat.le_refl _)⟩
  intro i hi
  rw [Nat.add_assoc]
  exact seam (atTime i (by omega)).1

theorem Stored.append (h : Stored x j 0 w)
    (e : Has x (j+2524*↑w.length) 5 23) : Delay.Stack x j w := by
  induction w generalizing j with
  | nil =>
    rw [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at e
    exact e
  | cons b l ih =>
    rw [Stored] at h
    rw [List.length_cons,show j+2524*↑(l.length+1:Nat)=j+2524+2524*↑l.length by omega] at e
    exact ⟨h.1.replace (Nat.le_refl _) (by cases b <;> decide +kernel),ih h.2 e⟩

theorem runBlock (h : Has x j 1236 (tile 0)) (e : Quiet x (j+1236) 13 (46*t)) :
    Quiet x j 5 (46*t) ∧ Has (frame x (46*t)) j 1236 block := by
  have f : Field x j 0 [] := ⟨h,True.intro⟩
  have a : edge j []=j+1236 := by simp [edge]
  have z := f.wait (t:=46*t) (by rw [a];exact e)
  have b := z.2.1
  rw [show tile (0+46*t)=tile 0 by unfold tile;rw [Nat.zero_add,Nat.mul_mod_right]] at b
  exact ⟨z.1,b.replace (Nat.le_refl _) (by decide +kernel)⟩

theorem align (h : Quiet x j r t) (e : r%46=p%46) : Quiet x j p t := by
  intro s hs
  rw [show rail (p+s)=rail (r+s) by unfold rail;rw [Nat.add_mod p s,Nat.add_mod r s,e]]
  exact h _ hs

theorem Field.pulse (h : Field x j 0 w) (e : Has x (edge j w) 5 23) :
    Quiet x j 5 (Delay.elapsed w+928) ∧ Has (frame x (Delay.elapsed w+928)) j 20 0x7d57 := by
  obtain ⟨pre,mark⟩ := (h.2.append e).wave
  obtain ⟨idle,ready⟩ := runBlock h.1 pre
  obtain ⟨pass,a⟩ := finish ready mark
  rw [add]
  exact ⟨idle.append (align pass (by omega)),a⟩

end Rule30.Quad.Glider.Rhythm
