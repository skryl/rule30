import Rule30.TrackAcreRewrite

/-! The four-tick experiment applies to every group at once. A
legal simultaneous replacement gives the complete X and Y tapes of
the new source word. No controller assumption is made on illegal
triples. -/
namespace Rule30.TrackAcre
open Stage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

theorem factor (w : Word) (i : Nat) (h : i<w.length) :
    ∃u v a,w=u++a::v ∧ i=u.length ∧ w[i]?=some a := by
  refine ⟨w.take i,w.drop (i+1),w[i],?_,?_,List.getElem?_eq_getElem h⟩
  · rw [←List.drop_eq_getElem_cons h,List.take_append_drop]
  rw [List.length_take,Nat.min_eq_left (by omega)]

theorem transmit (w : Word) (f : Nat → Trio) (i : Nat) (h : i<w.length) :
    let x := edit (run (code.row w) 40) X w.length f
    inspect (run x 4) Y w.length i=permute (decide (i=0)) (f i) := by
  obtain ⟨u,v,a,rfl,rfl,_⟩ := factor w i h
  dsimp only
  rw [List.length_append,List.length_cons,show u.length+(v.length+1)=u.length+1+v.length by omega]
  exact transfer _ _ _ _

theorem distinct (w : Word) (f g : Nat → Trio) :
    let x := run (code.row w) 40
    let m := w.length
    (∀i,i<m → inspect (run (edit x X m f) 4) Y m i=
      inspect (run (edit x X m g) 4) Y m i) → ∀i,i<m → f i=g i := by
  intro x m e i h
  have q := e i h
  rw [show inspect (run (edit x X m f) 4) Y m i=_ from transmit w f i h,
    show inspect (run (edit x X m g) 4) Y m i=_ from transmit w g i h] at q
  exact permutes _ _ _ q

def write (w : Word) (i : Nat) := Xsignals (w[i]?.getD false)
def updated (w v : Word) := edit (run (code.row w) 40) X w.length (write v)

theorem intended (w v : Word) (i : Nat) (h : i<w.length) :
    sectionAt (updated w v) (run (updated w v) 4) w.length i=shown (v[i]?.getD false) := by
  obtain ⟨u,z,a,rfl,rfl,_⟩ := factor w i h
  unfold updated
  rw [List.length_append,List.length_cons,show u.length+(z.length+1)=u.length+1+z.length by omega]
  exact substitute_plate u z a _ _ rfl

private theorem same_snapshot (x y r t : Row) (m : Nat)
    (h : ∀i,i<m → sectionAt x y m i=sectionAt r t m i)
    (j k : Nat) (l : j+k≤m) : snapshot x y m j k=snapshot r t m j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [snapshot,snapshot,h _ (by omega),ih _ (by omega)]

theorem alternate (w v : Word) (l : w.length=v.length) :
    let x := updated w v
    let s := TrackRibbon.source (TrackRibbon.input (basis v) false)
    snapshot x (run x 4) w.length 0 w.length=((Code.epoch s 4).tape,(Code.epoch s 5).tape) := by
  dsimp only
  refine Eq.trans ?_ (simultaneous v)
  rw [←l]
  apply same_snapshot _ _ _ _ _ _ _ _ (by omega)
  intro i h
  rw [intended w v _ h,l]
  obtain ⟨u,z,a,g,f,d⟩ := factor v i (by omega)
  rw [d,g,f,List.length_append,List.length_cons,
    show u.length+(z.length+1)=u.length+1+z.length by omega]
  exact (writes _ _ _).symm

end Rule30.TrackAcre
