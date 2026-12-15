import Rule30.CompassBellCrestBorrowSimulation

/-!
A single prescribed path depends only on the common height and
the command number. Its samples coincide with the successive
generated heads. The same physical site can be cleared in an
otherwise unchanged reached row to test dependence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Register (detector)

def site (h j : Nat) : Int :=
  Buffer.origin (Buffer.margin (length h)) (length h-j/18)-119
def tap (a : Input) (i : Nat) := scene a (visit a i) (site a.h (visit a i))
def cleared (a : Input) (i : Nat) :=
  Register.set (scene a (visit a i)) (site a.h (visit a i)) false

variable {a : Input} {i j : Nat} {rs : List Buffer.Command}

theorem address (l : i<a.h) (q : plan a=headOps a i++Buffer.pass::rs) :
    site a.h (visit a i)=Buffer.siteAt (headOps a i) rs := by
  have y : length a.h=slots a i+(rs.length+1) := by
    rw [←show (plan a).length=length a.h from spanAll a,q,List.length_append,
      List.length_cons,headSize]
  rw [site,Buffer.siteAt,aligns l,headSize,y,
    show (18*slots a i+3)/18=slots a i by omega,Nat.add_sub_cancel_left]

theorem sampled (l : i<a.h) :
    (a.atStep (visit a i)).tape.head?=some (tap a i) := by
  obtain ⟨v,q,k⟩ := liveHead l
  rw [tap,address l q]
  exact k

theorem value (l : i<a.h) : tap a i=carry a i :=
  Option.some.inj ((sampled l).symm.trans (reads (Nat.le_of_lt l)))

theorem order (a : Input) (l : i<j) (u : j<a.h) : visit a i<visit a j := by
  have g := more a.h (show i+1≤j from l)
  have p := within a i
  rw [total] at g
  rw [aligns (a:=a) (show i<a.h by omega),aligns u,slots,slots]
  omega

theorem travel (a : Input) (l : i<j) (u : j<a.h) :
    tick a (visit a i)<tick a (visit a j) ∧ site a.h (visit a j)<site a.h (visit a i) := by
  have p := order a l u
  refine ⟨strict a p,?_⟩
  obtain ⟨v,q⟩ := expose u
  have y : length a.h=slots a j+(v.length+1) := by
    rw [←show (plan a).length=length a.h from spanAll a,q,List.length_append,
      List.length_cons,headSize]
  have g := aligns (a:=a) (show i<a.h by omega)
  have k := aligns u
  unfold site Buffer.origin
  omega

theorem testAt (l : i<a.h) :
    tick a (visit a i)=Buffer.tickAt (headOps a i) := by
  rw [arrived l,Buffer.tickAt,headSize];rfl

theorem intervention (l : i<a.h) (q : plan a=headOps a i++Buffer.pass::rs) {t : Nat} (h : 0<t) :
    run (cleared a i) t=edited a i rs (tick a (visit a i)+t) := by
  rw [cleared,scene,address l q,edited,Buffer.intervention,testAt l,
    if_neg (by omega),Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
