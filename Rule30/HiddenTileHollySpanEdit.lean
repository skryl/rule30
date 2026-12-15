import Rule30.HiddenTileHollySpanColumn

/-! A single admission can edit any of the three pending decisions.
The western continuation and both other decisions are preserved.
The normal simulation uses no edits. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)

def Joined (x : Row) (k : Nat) (v a b c : Bool) (ds : Word) :=
  Ready (run (change x k v) 2550) (control ds) (k+1) (reg a b c ds (k+1))

variable {x : Row} {a b c d e f v : Bool} {ds : Word} {k j : Nat}

theorem replaceDigit (a b c v : Bool) : Hub.shift (triple a b c) v=triple b c v := by
  decide +revert +kernel

theorem splice (g : Loaded x a b c ds)
    (h : Hub.shift (reg a b c ds k) v=reg d e f ds (k+1)) : Joined x k v d e f ds := by
  have w := Ready.write g k v
  rw [Nat.zero_add] at w
  rw [Joined,←h]
  exact w

theorem Loaded.switch (g : Loaded x a b c ds) (v : Bool) :
    Joined x 0 v v b c ds ∧ Joined x 1 v a v c ds ∧ Joined x 2 v a b v ds := by
  refine ⟨splice g ?_,splice g ?_,splice g ?_⟩
  · rw [(start v b c ds).1];exact replaceDigit a b (!c) v
  · rw [(start a b c ds).1,(start a v c ds).2.1,replaceDigit]
  rw [(start a b c ds).2.1,(start a b v ds).2.2,replaceDigit]

theorem half (a b c : Bool) (ds : Word) (l : j<ds.length) :
    reg a b c ds (date j+1)=triple b c (a ^^ digit ds j) ∧
    reg a b c ds (date j+2)=triple c (a ^^ digit ds j) b ∧
    reg a b c ds (date j+3)=triple (a ^^ digit ds j) b (!c) := by
  obtain ⟨r,s,u,_⟩ := settings l
  rw [step a b c ds (date j+2),step a b c ds (date j+1),step a b c ds (date j),
    saved _ _ _ _ _ (by omega),r,s,u,turn,turn,turn]
  simp

theorem Loaded.overwrite (g : Loaded x a b c ds) (l : j<ds.length) (v : Bool) :
    Joined x (date j) (v ^^ digit ds j) v b c ds ∧
    Joined x (date j+1) v a v c ds ∧ Joined x (date j+2) (!v) a b v ds := by
  refine ⟨splice g ?_,splice g ?_,splice g ?_⟩
  · rw [saved _ _ _ _ _ (by omega),(half v b c ds l).1,replaceDigit]
  · rw [(half a b c ds l).1,(half a v c ds l).2.1,replaceDigit]
  rw [(half a b c ds l).2.1,(half a b v ds l).2.2,replaceDigit]

theorem Joined.after (h : Joined x k v a b c ds) (n : Nat) :
    Ready (orbit (run (change x k v) 2550) n) (control ds) (k+1+n) (reg a b c ds (k+1+n)) := by
  rw [rewind]
  exact Ready.after h n

theorem Joined.release (h : Joined x k v a b c ds) (l : k<drain ds) :
    Ready (orbit (run (change x k v) 2550) (drain ds-(k+1))) post 0 (triple a b c) := by
  have e := h.after (drain ds-(k+1))
  rw [Nat.add_sub_of_le (show k+1≤drain ds by omega),Ready,aligned (Nat.le_refl _) (by omega),
    drain,saved _ _ _ _ _ (Nat.le_refl _)] at e
  exact e

theorem Joined.future (h : Joined x k v a b c ds) (l : k<drain ds) (t : Nat) :
    let z := orbit (run (change x k v) 2550) (drain ds-(k+1))
    detector.fires (run z t) ↔ ∃u,t=anchor u ∧ source a b c ds (drain ds+u)=[] := by
  dsimp only
  rw [(h.release l).spatial]
  apply exists_congr
  intro u
  have e : state (maps post) 0 (triple a b c) u=tail (triple a b c) u := by
    induction u with
    | zero => rfl
    | succ u ih => rw [state,Nat.zero_add,ih,tail];rfl
  rw [e,empty]

theorem Joined.effect (h : Joined x k v a b c ds) (l : k<drain ds) :
    detector.eventually (orbit (run (change x k v) 2550) (drain ds-(k+1))) ↔
      ¬(a=false ∧ b=true ∧ c=true) := by
  rw [←result a b c ds]
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨u,_,e⟩ := (h.future l t).mp g
    exact ⟨_,e⟩
  rintro ⟨m,e⟩
  have q : drain ds≤m := Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u e)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le q
  exact ⟨_,(h.future l _).mpr ⟨u,rfl,e⟩⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Span
