import Rule30.CompassBellApertureSevenSelector

namespace Rule30.Watched.Control.Seven.Edge

def paste (r : Rail) (s : Row) : Row := fun i =>
  if i≤0 then r (-i).toNat else s i

def copy (e : Bool) (s : Row) := if e then flip s 17 else s

def Result (s : Row) (z : Bool) (t : Nat) :=
  if z then First s t else ¬alarm.eventually s

theorem capturedInput {s : Row} {a b : Bool}
    (h : Prefix s (widthAt a b) (wordAt a b)) (e : Bool) :
    capture (copy e s) 64%2^widthAt a b=sampleWord a b e := by
  apply Match.clip
  intro i l
  have u : widthAt a b≤64 := by cases a <;> cases b <;> decide
  rw [captured _ _ _ (by omega),copy,toggled]
  cases e
  · exact h i l
  simp only [if_true,flip,Nat.testBit_xor,Nat.testBit_two_pow,h i l]
  by_cases q : i=16
  · subst i;simp
  simp [q,Ne.symm q,show ¬(1+↑i:Int)=17 by omega]

theorem finishAt {s : Row} {q : Rail} {value : Bool} {d : Nat} (small : d<64)
    (run0 : ∃ z,z.testBit 0=value ∧ Gap (build q (capture s 64)) d (build terminal z)) :
    Result (paste q s) value d := by
  let x := capture s 64
  obtain ⟨z,u,g⟩ := run0
  have w (i : Int) (l : i≤↑(64:Nat)) :
      paste q s i=build q x i := by
    rw [paste,build]
    split
    · rfl
    unfold x
    rw [captured _ _ _ (by omega),show (1+↑(i-1).toNat:Int)=i by omega]
  rw [Result,←u]
  cases r : z.testBit 0
  · have a := Control.one alternating false z (fun _ => r)
    have c : Closed (run (paste q s) (d+1)) := by
      intro i
      rw [cone w (d+1) _ (by omega),run]
      change step (run (build q (capture s 64)) d) _=_
      rw [g.eq,terminal,a,Control.left]
    change ¬alarm.eventually _
    rintro ⟨t,v⟩
    by_cases e : t<d
    · apply g.silent _ e
      rw [Watched.alarm_iff] at v ⊢
      rw [cone w _ 0 (by omega),cone w _ 1 (by omega)] at v
      exact v
    by_cases l : t=d
    · subst t
      rw [Watched.alarm_iff,cone w _ 1 (by omega)] at v
      unfold x at v
      rw [g.eq,Control.edge,r] at v
      exact Bool.false_ne_true v.2
    exact c.silent ⟨t-(d+1),by rw [←run_add,show (d+1)+(t-(d+1))=t by omega];exact v⟩
  change First _ _
  apply localFirst w small
  apply g.report
  rw [Watched.alarm_iff,Control.center,Control.edge,r]
  exact ⟨rfl,rfl⟩

theorem selected {s : Row} {a b : Bool}
    (h : Prefix s (widthAt a b) (wordAt a b)) (e inv : Bool) :
    Result (paste (selector inv) (copy e s)) (outcome a b e inv) 53 := by
  exact finishAt (by decide) (routes a b e inv (capturedInput h e))

end Rule30.Watched.Control.Seven.Edge
