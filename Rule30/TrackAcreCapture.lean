import Rule30.TrackAcreZone

/-! A replacement row at tick 283 can be used in the last position
of every Y bank. A band swap changes just one measured position,
even though its physical support can be much wider. -/
namespace Rule30.TrackAcre
open TrackRibbon (Group useful burst program)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def capture (x r : Row) (n : Nat) : Nat → Nat → Word
  | _,0 => []
  | j,k+1 => middle x r n j ++ capture x r n (j+1) k

theorem split_capture (x r : Row) (n i j k : Nat) :
    capture x r n i (j+k)=capture x r n i j ++ capture x r n (i+j) k := by
  induction j generalizing i with
  | zero => simp [capture]
  | succ j ih =>
    rw [Nat.succ_add,capture,capture,ih,List.append_assoc,show i+1+j=i+(j+1) by omega]

theorem same (x r : Row) (n i m : Nat)
    (h : ∀j,i≤j → j<i+m → r (stop n j)=run x 283 (stop n j)) :
    capture x r n i m=(gather x n i m).2.1 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [capture,identical _ _ _ _ (h i (by omega) (by omega)),ih _ (by
      intro j a b;exact h j (by omega) (by omega)),gather]
    rfl

theorem segment (gs u v w : List Group) (b : Bool) (h : gs=u++v++w) :
    (gather (install gs b) (count gs.length) u.length v.length).2.1=TrackKiln.ledger (burst v) := by
  induction v generalizing u with
  | nil => rfl
  | cons g v ih =>
    have a := ih (u++[g]) (by simp [h])
    rw [List.length_append,List.length_singleton] at a
    have d : gs=u++g::(v++w) := by simp [h]
    rw [List.length_cons,gather,TrackRibbon.add,a,d,window]
    simp only [TrackRibbon.expected,TrackKiln.ledger,burst,List.map_cons,List.flatMap_cons,
      List.flatMap_append]

theorem untouched (u v : List Group) (g : Group) (b : Bool) (j : Nat)
    (h : j≠u.length) (k : j<u.length+1+v.length) :
    run (row u v g b false) 283 (stop (total u v) j)=
      run (row u v g b true) 283 (stop (total u v) j) := by
  apply (isolated u v g b).2.2
  rcases show j<u.length ∨ j>u.length by omega with a|a
  · right
    have m := monotone a
    unfold stop sensor site;omega
  left
  rw [lower]
  split
  · rename_i d
    subst v
    rw [List.length_nil] at k;omega
  unfold stop sensor site
  rcases Nat.eq_or_lt_of_le (show u.length+1≤j by omega) with r|r
  · rw [r];exact Int.le_refl _
  have := monotone r;omega

def short (u v : List Group) := burst u ++ true::burst v

theorem altered (u v : List Group) (g : Group) (b : Bool) :
    let x := row u v g b true
    let r := run (row u v g b false) 283
    capture x r (total u v) 0 (u.length+1+v.length)=TrackKiln.ledger (short u v) := by
  let x := row u v g b true
  let r := run (row u v g b false) 283
  let n := total u v
  let gs := groups u v g true
  have a : (gather x n 0 u.length).2.1=TrackKiln.ledger (burst u) := by
    rw [show n=count gs.length from (amount _ _ _ _).symm]
    exact segment gs [] u (set g true::v) b rfl
  have z : (gather x n (u.length+1) v.length).2.1=TrackKiln.ledger (burst v) := by
    rw [show n=count gs.length from (amount _ _ _ _).symm]
    have e := segment gs (u++[set g true]) v [] b (by simp [gs,groups])
    rwa [List.length_append,List.length_singleton] at e
  have f : middle x r n u.length=TrackKiln.Y true := by
    have m := (isolated u v g b).2.1
    rw [←amount u v g true] at m
    rw [show n=count gs.length from (amount _ _ _ _).symm]
    exact shortened u v (set g true) b rfl r m
  change capture x r n 0 _=_
  rw [show u.length+1+v.length=u.length+(v.length+1) by omega,
    split_capture,Nat.zero_add,capture,
    same _ _ _ 0 u.length (by intro j l h;exact untouched _ _ _ _ _ (by omega) (by omega)),
    same _ _ _ (u.length+1) v.length (by intro j l h;exact untouched _ _ _ _ _ (by omega) (by omega)),a,f,z]
  simp [short,TrackKiln.ledger,List.flatMap_append]

end Rule30.TrackAcre
