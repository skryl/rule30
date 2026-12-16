import Rule30.DoubleRelayBobbinTrackPulseCountCommand

/-! All service marks, ordered by the ranks of the actual generated
packets. The local sensor uses only site two. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair)
set_option Elab.async false

def line (w : List Pair) (f : Edits) := trace (stock w) (row w) f
def due (u : List Pair) (q : Pair) (f : Edits) := date (slots u) q f

theorem delivered (w : List Pair) (f : Edits) (t : Nat) :
    last (line w f) t ↔ ∃u q v,w=u++q::v ∧ t=due u q f := by
  rw [line,service (installed w)]
  constructor
  · rintro ⟨i,q,g,rfl⟩
    obtain ⟨u,v,rfl,rfl⟩ := (whereAt _ _ _).mp g
    exact ⟨u,q,v,rfl,rfl⟩
  rintro ⟨u,q,v,rfl,rfl⟩
  exact ⟨_,_,here _ _ _,rfl⟩

theorem scheduled (u : List Pair) (q : Pair) (v : List Pair) (f : Edits) :
    due u q f=35*(rank u q v-(input (u++q::v)).length)+
      (if verdict (f (slots u)) q then 547 else 555) := by
  rw [due,date,start,stop,rank,(size u).2]
  split <;> omega

theorem stride (u : List Pair) (q r : Pair) (f : Edits) :
    due (u++[q]) r f + stop q (f (slots u)) =
      due u q f + 35*(born q).length + stop r (f (slots (u++[q]))) := by
  unfold due date start
  rw [taller,(width q).2]
  omega

theorem range (u : List Pair) (q r : Pair) (f : Edits) :
    let d := due (u++[q]) r f - due u q f
    560*(1+q.2.toNat)≤d+8 ∧ d≤560*(1+q.2.toNat)+8 := by
  have e := stride u q r f
  rw [(width q).2] at e
  unfold stop at e
  dsimp only
  split at e <;> split at e <;> omega

theorem vacant (u : List Pair) (q : Pair) (v : List Pair) (m : Nat)
    (l : slots u<m) (r : m<slots (u++[q])) : stock (u++q::v) m=none := by
  rw [taller] at r
  cases b : q.2
  · rw [b] at r
    change m<_+0 at r
    omega
  rw [b] at r
  change m<_+1 at r
  rw [stock,layout,List.flatMap_append,List.flatMap_cons,
    List.getElem?_append_right (show (u.flatMap chunk).length≤m from Nat.le_of_lt l),
    show m-(u.flatMap chunk).length=1 by change m-slots u=1;omega]
  simp [chunk,b]

theorem order {m n : Nat} {q r : Pair} {f : Edits} (e : date m q f<date n r f)
    (d : m=n → q=r) : m<n := by
  have a : m≠n := by intro h;rw [h,d h] at e;omega
  unfold date start stop at e
  split at e <;> split at e <;> omega

theorem consecutive (u : List Pair) (q r : Pair) (v : List Pair) (f : Edits) :
    let X := line (u++q::r::v) f
    last X (due u q f) ∧ last X (due (u++[q]) r f) ∧
    ∀s,due u q f<s → s<due (u++[q]) r f → ¬last X s := by
  dsimp only
  refine ⟨(delivered _ _ _).mpr ⟨_,_,_,rfl,rfl⟩,
    (delivered _ _ _).mpr ⟨u++[q],r,v,by simp,rfl⟩,?_⟩
  intro s l h z
  obtain ⟨m,p,e,rfl⟩ := (service (installed _) f _).mp z
  have a := here u q (r::v)
  have b := here (u++[q]) r v
  rw [List.append_assoc,List.singleton_append] at b
  have d := order l (by intro y;rw [y] at a;exact Option.some.inj (a.symm.trans e))
  have c := order h (by intro y;rw [y] at e;exact Option.some.inj (e.symm.trans b))
  rw [vacant u q _ m d c] at e
  contradiction

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
