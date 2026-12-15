import Rule30.HiddenTileOakTime

/-! The gated parity decision is a fixed local observation. Three
copies of the same single-site word are tested at fixed delays.
An earlier occupied raw contact is decisive, however far away. -/
namespace Rule30.HiddenTile.Oak
open Ash (period)

def parityCode (s : Bool) := encode script (fun w => 2*w.length+2) (fun _ => s)
def row (w : List Bool) (s : Bool) := (parityCode s).row w
def tripped (r : Nat → Row) (t : Nat) :=
  found r t ∧ found r (t+period) ∧ found r (t+2*period)

variable {x : Row} {m : Menu} {n k d j i t : Nat} {r : Nat → Row} {b : Nat → Bool}
  {s : Bool} {w : List Bool}

theorem SignalsUntil.triple (g : SignalsUntil r b n) :
    tripped r t ↔ ∃ i,i+2≤n ∧ t=anchor i+45 ∧ Oak.triple b i := by
  rw [tripped,g.decode,g.decode,g.decode]
  constructor
  · rintro ⟨⟨i,_,f,u⟩,⟨j,_,h,v⟩,⟨k,l,q,e⟩⟩
    have j1 : j=i+1 := by unfold anchor at *;unfold period at *;omega
    have k1 : k=i+2 := by unfold anchor at *;unfold period at *;omega
    subst j k
    exact ⟨i,l,f,u,v,e⟩
  rintro ⟨i,l,e,u,v,z⟩
  exact ⟨⟨i,by omega,e,u⟩,⟨i+1,by omega,by unfold anchor at *;unfold period at *;omega,v⟩,
    ⟨i+2,l,by unfold anchor at *;unfold period at *;omega,z⟩⟩

theorem prepared (w : List Bool) (s : Bool) :
    row w s=launchRow (script w) (2*w.length+2) s := loadedRow _ _ _ _

theorem entered (w : List Bool) (s : Bool) :
    Loaded (script w) (2*w.length+2) 0 (row w s) ∧ row w s 0=s := by
  rw [prepared]
  exact installedRow ..

theorem literalSelector (w : List Bool) :
    Mast.flip (row w false) 0=row w true := by
  rw [prepared,prepared,changeBit]

theorem rawReplies (w : List Bool) (s : Bool) (l : i≤2*w.length+2) :
    Spruce.Window (tape (row w s) i) (replies w s i) ∧
    (marked (row w s) i ↔ replies w s i=true) := by
  obtain ⟨g,e⟩ := entered w s
  have h := g.window l
  rw [e] at h
  exact ⟨h,(Cedar.transcript h 0).2.2.2.2.2⟩

theorem timeline (w : List Bool) (s : Bool) :
    SignalsUntil (run (row w s)) (replies w s) (2*w.length+2) := by
  obtain ⟨g,e⟩ := entered w s
  have h := g.signal
  rw [e] at h
  exact h

theorem tripleAt (w : List Bool) (s : Bool) (t : Nat) :
    tripped (run (row w s)) t ↔ t=anchor (2*w.length)+45 ∧ key w s=false := by
  rw [(timeline w s).triple]
  simp only [test]
  constructor
  · rintro ⟨i,_,e,rfl,u⟩
    exact ⟨e,u⟩
  exact fun h => ⟨2*w.length,by omega,h.1,rfl,h.2⟩

theorem reported (w : List Bool) :
    (∃t,tripped (run (row w true)) t) ↔ w.count true%2=1 := by
  simp only [tripleAt,odd]
  simp

theorem sensitive (h : marked (row w s) k) (l : k≤2*w.length) (c : Strike d j) :
    (∀t,tripped (edit (row w s) k d j) t ↔ t=anchor (2*w.length)+45 ∧ key w s=true) ∧
    ((∃t,tripped (edit (row w s) k d j) t) ↔ ¬∃t,tripped (run (row w s)) t) ∧
    ∀i,k<i → i≤2*w.length+2 →
      Spruce.Window (window (edit (row w s) k d j (period*i))) (struck w s k i) := by
  obtain ⟨g,e⟩ := entered w s
  have p : k≤2*w.length+2 := by omega
  have f := g.veto p h c
  rw [e] at f
  have q : SignalsUntil (edit (row w s) k d j) (struck w s k) (2*w.length+2) := f
  have a := (rawReplies w s p).2.mp h
  have u (t : Nat) :
      tripped (edit (row w s) k d j) t ↔ t=anchor (2*w.length)+45 ∧ key w s=true := by
    rw [q.triple]
    simp only [reversedTest a l]
    constructor
    · rintro ⟨i,_,v,rfl,z⟩
      exact ⟨v,z⟩
    exact fun v => ⟨2*w.length,by omega,v.1,rfl,v.2⟩
  refine ⟨u,?_,?_⟩
  · simp only [u,tripleAt]
    simp
  intro i b v
  have z := g.later p h c v b
  rw [e] at z
  exact z

end Rule30.HiddenTile.Oak
