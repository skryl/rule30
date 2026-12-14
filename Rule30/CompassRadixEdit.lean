import Rule30.CompassRadixChain

/-!
A comparison changes exactly one displayed output after the final
decision of a command. The later peer readings on that same ray
are complemented. All earlier-address traces in between survive.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open Gray (gray)
open Ruler (frame)
variable (q : Panel)

def changed (n k : Nat) :=
  Turn.flip (frame (q.row n) (q.markAt n k)) (q.tap (k+1))

def edited (n k : Nat) :=
  frame (q.changed n k) (q.span n (write n k)-q.markAt n k)

theorem edit {w n k : Nat} (h : terminal w n k) :
    let r := q.tap (k+1)
    let y := frame (q.row n) (q.markAt n k)
    q.changed n k r=(!y r) ∧ (∀ i, i≠r → q.changed n k i=y i) ∧
      Rightmost (q.edited n k) (q.row (write n k)) r := by
  have a := Turn.isolated (frame (q.row n) (q.markAt n k)) (q.tap (k+1))
  refine ⟨a.1,a.2,?_⟩
  have u := Turn.contrast (frame (q.row n) (q.markAt n k)) (q.tap (k+1))
    (q.span n (write n k)-q.markAt n k)
  rw [←Ruler.add,Nat.add_sub_of_le (Nat.le_of_lt (q.physical h).2.2.2.1),
    q.done (show moves w n (write n k) from ⟨k,h,rfl⟩)] at u
  exact u

theorem later {w n k : Nat} (h : terminal w n k)
    {y : Row} (u : Rightmost y (q.row n) (q.tap (k+2))) :
    let z := frame y (q.offset n k)
    HeadContact.Stops z q.source (q.distance k) ∧ q.peer z k=true ∧
      ∀ t≤q.span n (write n k)+q.last k, q.trace w y t=none := by
  obtain ⟨m,b,e,_⟩ := q.terminalVisit h
  have v : Rightmost (frame y (q.offset n k)) (q.atStage n k) (q.tap (k+2)) :=
    Ruler.front u _
  have f : q.peer (frame y (q.offset n k)) k=(!q.peer (q.atStage n k) k) :=
    Bool.eq_not_of_ne (Ruler.front v (q.sample k 1)).1
  rw [(q.physical h).2.1] at f
  rw [e] at v
  exact ⟨q.sameStop b v (q.decreasing (by omega)),f,fun _ s => q.forced h u s⟩

theorem tracks {w c b k : Nat} {p : Program} (a : 0<w) (h : link w p c b k) (i : Nat) :
    let n := rank w p c
    let y := frame (q.edited n (k+1)) (q.elapsed w p (c+1) i)
    Rightmost y (q.row (rank w p (c+1+i))) (q.tap (k+2)) := by
  obtain ⟨u,e⟩ := counter a p c
  rw [h.1] at u e
  have v := (q.edit u).2.2
  rw [←e] at v
  have z := Ruler.front v (q.elapsed w p (c+1) i)
  rw [(q.reaches a p (c+1) i).2.2] at z
  exact z

theorem intact {w c b k : Nat} {p : Program} (a : 0<w) (h : link w p c b k)
    {i : Nat} (v : i<b) (t : Nat) :
    let n := rank w p c
    let y := frame (q.edited n (k+1)) (q.elapsed w p (c+1) i)
    q.trace w y t=q.trace w (q.row (rank w p (c+1+i))) t :=
  q.preserved (counter a p _).1 (h.2.2 _ v) (q.tracks a h i) t

theorem denied {w c b k : Nat} {p : Program} (a : 0<w) (h : link w p c b k) :
    let n := rank w p c
    let r := rank w p (c+1+b)
    let s := rank w p (c+1+b+1)
    let y := frame (q.edited n (k+1)) (q.elapsed w p (c+1) b)
    let z := frame y (q.offset r k)
    HeadContact.Stops z q.source (q.distance k) ∧ q.peer z k=true ∧
      ∀ t≤q.span r s+q.last k, q.trace w y t=none := by
  obtain ⟨u,e⟩ := counter a p (c+1+b)
  rw [h.2.1] at u e
  dsimp only
  rw [e]
  exact q.later u (q.tracks a h b)

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
