import Rule30.HiddenTileAshLeast

/-! A second command keeps the result in circulation. The live
orbit consumes an occupied generated head on every turn. Either
veto of any one turn leaves all later raw windows cold. -/
namespace Rule30.HiddenTile.Ash

def current (s : Bool) (k : Nat) := run (start true s) (period*k)

variable {x : Row} {s : Bool} {r : Nat → Row}

theorem held (s : Bool) (k : Nat) : Ready true (current s k) ∧ current s k 0=s := by
  obtain ⟨g,e⟩ := initialized true s
  exact ⟨g.again _,(g.after (by simp) k).trans e⟩

theorem repeated (s : Bool) (k : Nat) :
    Spruce.Window (tape (current s k)) s ∧
    (Cedar.occupied (tape (current s k)) ↔ s=true) ∧
    Cedar.result (tape (current s k))=tape (current s (k+1)) 29 := by
  have h := (held s k).1.window
  have q := (held s (k+1)).1.window
  rw [(held ..).2] at h q
  exact ⟨h,(Cedar.transcript h 0).2.2.2.2.2,h.lastBit.trans q.firstBit.symm⟩

theorem copied (s : Bool) (k : Nat) (i : Nat) (l : i<232) :
    tape (current s (k+1)) i=tape (current s k) i := by
  have h := (repeated s k).1 i l
  have q := (repeated s (k+1)).1 i l
  simpa only [Int.zero_add] using q.trans h.symm

theorem Course.cold (g : Course true r false) (k : Nat) :
    Spruce.Window (tape (r (period*(k+1)))) false := by
  have h := g.advance
  have f := (h.1.again k).window
  rw [h.1.after (by simp),h.2] at f
  rw [Nat.mul_succ,Nat.add_comm,g.later]
  exact f

theorem switched {k : Nat} (l : 0<k) :
    let x := start true true
    let z := current true k
    Oscillates x period ∧
    Birch.At Spruce.reader (tape z) 49 3 [] 98 122 ∧
    first (splice x k (writer z)) (period*k+13004) ∧
    first (splice x k (child z)) (period*k+13004) ∧
    ∀m,Spruce.Window (tape (writer z (period*(m+1)))) false ∧
      Spruce.Window (tape (child z (period*(m+1)))) false := by
  obtain ⟨a,s⟩ := held true k
  obtain ⟨g,e⟩ := initialized true true
  have u := a.writer s
  have v := a.child s
  have p : (true && start true true 0)=start true true 0 := by simp
  have z : false≠start true true 0 := by rw [e];decide
  exact ⟨g.repeat p,(contacts a s).2.1,splice_first g p u z l,splice_first g p v z l,
    fun m => ⟨u.cold m,v.cold m⟩⟩

theorem persistent (k m : Nat) :
    Spruce.Window (tape (wake true k (period*k+period*m))) true := by
  obtain ⟨a,h⟩ := activated true k
  have e : wake true k (period*k+period*m)=run (chosen true k) (period*m) := by
    rw [wake,Alder.change,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl
  rw [e]
  have g := (a.again m).window
  rwa [a.after (by simp),h] at g

end Rule30.HiddenTile.Ash
