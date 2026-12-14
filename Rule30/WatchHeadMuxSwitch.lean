import Rule30.WatchHeadMux

/-!
Control of the next write by the literal triple. The lower half-line
supplies the entire remaining program. It is protected even if all
three sites are replaced together. These edits are comparisons.
-/
namespace Rule30.HeadMux
open Packet Plan.Packed Routing PhaseReader PhaseReader.Memory.Route Strip

def Guard (x : Row) := Has x 0 5 17

private def low : Op := ⟨4,5,17,4⟩

private theorem lowSafe : low.Safe := by
  constructor
  · decide
  · decide
  · change ∀ i : Fin 8, ∀ j : Fin 8, low.guard i.val j.val = true
    decide +kernel

variable {x y : Row} {a b p : Bool} {d : Card}

theorem Stored.guard (h : Stored x a b p) : Guard x := by
  exact Has.replace h (by decide) (by cases a <;> cases b <;> cases p <;> decide +kernel)

theorem Guard.shield (h : Guard x) (k : Guard y) (e : Same x y 0) :
    Same (front x 4) (front y 4) 0 := by
  have cmd : low.Present (atSite x 5) := by
    change Has (atSite x 5) (-5) 5 17
    intro i hi
    rw [atSite,show 5+(-(5:Int)+i)=0+i by omega]
    exact h i hi
  have s : Same (atSite x 5) (atSite y 5) 0 := by
    intro i hi
    by_cases lt : 5+i < 0
    · exact e _ lt
    have t := h (5+i).toNat (by omega)
    rw [atSite,atSite,←show 0+↑(5+i).toNat=5+i by omega,←t]
    exact k _ (by omega)
  have u := Op.shield lowSafe cmd s
  rw [Connect.turn_eq,Connect.turn_eq,Connect.local_eq,Connect.local_eq] at u
  intro i hi
  have v := u i hi
  change front x 4 (5+(-5+i)) = front y 4 (5+(-5+i)) at v
  rwa [show 5+(-5+i)=i by omega] at v

private theorem fixedBits (d : Card) (z : Fin 32) :
    agree 5 (evolve (join 1 24 (code d) z.val) 12) 17 = true := by
  cases d with
  | pad => decide +revert +kernel
  | pair a b => decide +revert +kernel

theorem guard (c : (command d).Present x) : Guard (view x 12) := by
  let f (i : Nat) := x (-24+↑(24:Nat)+i)
  have v : Has x (-24+↑(24:Nat)) 5 (pack f 5) := by
    intro i hi
    simp [pack_bit,hi,f]
  have u := Has.append (j:= -24) (n:=24) (a:=code d) c v
  have z := (u.after (m:=5) 12 (by decide)).replace (m:=5)
    (by decide) (fixedBits d ⟨_,pack_lt f 5⟩)
  intro i hi
  rw [z _ hi,view,atSite,front]
  congr 1
  omega

/-- At tick 12 the light cone of the unread cells does not reach
the old address. The remaining four ticks are protected by the guard. -/
theorem shield (d : Card) : Protected (command d) := by
  intro x y cmd same
  have cy : (command d).Present y := Op.Present.other cmd (fun i hi => (same i hi).symm)
  have lo : Same (view x 12) (view y 12) 0 := by
    intro i hi
    unfold view atSite front
    apply light_cone
    intro j _ hj
    exact same j (by omega)
  rw [←view_end,←view_end,show 16=12+4 by decide,view_add,view_add]
  exact (guard cmd).shield (guard cy) lo

/-- At tick 11 the control cell alone sets the choice. -/
def switchAt (x : Row) (p : Bool) : Row := fun i => if i = 7 then p else x i

theorem Before.switch (h : Before x a b p) (q : Bool) :
    Before (switchAt x q) a b q := by
  have e : ∀ a b p q : Bool, ∀ j : Fin 10, (setup a b q).testBit j.val =
      if j.val=7 then q else (setup a b p).testBit j.val := by decide +kernel
  intro i hi
  rw [e a b p q ⟨i,hi⟩]
  simp [switchAt,show (↑i:Int)=7 ↔ i=7 by omega,show (setup a b p).testBit i = x i by simpa using h i hi]

theorem Before.swap (h : Before x a b p) (q : Bool) :
    Stored (front (switchAt x q) 1) (writeA a q) (writeB b q) q ∧
    Same (front x 1) (front (switchAt x q) 1) 0 := by
  refine ⟨(h.switch q).write,?_⟩
  intro i hi
  unfold front
  apply light_cone
  intro j _ hj
  simp [switchAt,show j ≠ 7 by omega]

/-- Post-write substitutions in order A, B, address. -/
def put (x : Row) (a b p : Bool) : Row := fun i =>
  if i=7 then a else if i=5 then b else if i=6 then p else x i

theorem outside (x : Row) (a b p : Bool) (i : Int)
    (h : i≠5 ∧ i≠6 ∧ i≠7) : put x a b p i = x i := by
  simp [put,h.1,h.2.1,h.2.2]

theorem Stored.same (h : Stored x a b p) : put x a b p = x := by
  funext i
  unfold put
  split
  · subst i; exact h.read.1.1.symm
  split
  · subst i; exact h.read.1.2.symm
  split
  · subst i; exact h.read.2.symm
  rfl

theorem Guard.put (h : Guard x) (u v q : Bool) :
    Stored (HeadMux.put x u v q) u v q := by
  have e : ∀ a b p : Bool, ∀ j : Fin 8, (record a b p).testBit j.val =
      if j.val=7 then a else if j.val=5 then b else if j.val=6 then p
      else (17:Nat).testBit j.val := by decide +kernel
  intro i hi
  rw [e u v q ⟨i,hi⟩]
  simp only [HeadMux.put,Int.zero_add,
    show (↑i:Int)=7 ↔ i=7 by omega,show (↑i:Int)=5 ↔ i=5 by omega,
    show (↑i:Int)=6 ↔ i=6 by omega]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simpa only [Int.zero_add] using h i (by omega)

theorem Guard.emit (h : Guard x) (u v q : Bool) :
    Address (front (HeadMux.put x u v q) 4) (choose u v q) ∧
    Same (front x 4) (front (HeadMux.put x u v q) 4) 0 := by
  refine ⟨(h.put u v q).emit,h.shield (h.put u v q).guard ?_⟩
  exact fun i hi => (outside _ _ _ _ _ (by omega)).symm

end Rule30.HeadMux
