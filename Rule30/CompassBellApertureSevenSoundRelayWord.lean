import Rule30.CompassBellApertureSevenSoundRelayPanel

/-! Every data letter can be changed by a one-cell edit to
the actual run at its own launch time. The edited state equals
the entire row on the alternate input at the same time. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)

def streamEnd : Bits → Bits
  | [] => []
  | d::v => [false,false,false,false]++stream (d::v).dropLast++[v.getLastD d]

def job (u v : Bits) (a : Bool) := body u++a::streamEnd v

theorem tail (d : Bool) (v : Bits) :
    v.dropLast++[v.getLastD d]=if v=[] then [d] else v := by
  induction v generalizing d with
  | nil => rfl
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons c v =>
      have h := ih d
      rw [if_neg (by simp)] at h
      exact congrArg (List.cons a) h

theorem scriptAt (u v : Bits) (a : Bool) :
    script (u++a::v).dropLast ((u++a::v).getLastD false)=job u v a := by
  cases v with
  | nil =>
    rw [List.dropLast_concat,List.getLastD_concat]
    rfl
  | cons d v =>
    rw [List.dropLast_append_of_ne_nil (by simp : a::d::v≠[])]
    have z : (u++a::d::v).getLastD false=v.getLastD d := by
      rw [←show (a::d::v).dropLast++[(a::d::v).getLastD false]=a::d::v from
        by rw [tail,if_neg (by simp)],←List.append_assoc,List.getLastD_concat]
      cases v <;> rfl
    rw [z,show (a::d::v).dropLast=a::(d::v).dropLast from rfl]
    rw [script,job,body,body,stream,stream,List.flatMap_append,List.flatMap_cons,block]
    simp only [streamEnd,stream,List.append_assoc,List.cons_append,List.nil_append]

private theorem shared {w z : Bits} (b : Bool) (l : w.length=z.length) :
    ∀i≥pin 196 w.length,run (Mark.physical w b) 196 i=run (Mark.physical z b) 196 i := by
  have high (j : Int) (h : j≥Mark.ray w.length) : Mark.physical w b j=Mark.physical z b j := by
    let k := (j-Mark.ray w.length).toNat
    have a := Mark.above w b k
    have d := Mark.above z b k
    rw [←l] at d
    have e : Mark.ray w.length+↑k=j := by unfold k;omega
    rw [e] at a d
    exact a.trans d.symm
  intro i g
  have h := Ruler.same high 196 (i-196) (by unfold Mark.ray;omega)
  rwa [Ruler.frame,Ruler.frame,show (↑(196:Nat):Int)=196 from rfl,Int.sub_add_cancel] at h

def input (u v : Bits) (a b : Bool) := b::(u++a::v)
def nbits (u v : Bits) := u.length+v.length

theorem normalized (u v : Bits) (a b : Bool) :
    code.row (input u v a b)=Mark.physical (job u v a) b := by
  rw [code,Shell.encoded]
  change (mount (u++a::v).dropLast b ((u++a::v).getLastD false)).x=_
  simp only [mount,cells,scriptAt]

theorem amount (u v : Bits) (a : Bool) : (job u v a).length=total (nbits u v) := by
  rw [←scriptAt,size,List.length_dropLast,List.length_append,List.length_cons]
  unfold nbits;congr 1

theorem sees (u v : Bits) (a b : Bool) :
    run (code.row (input u v a b)) (letter u.length) (address (nbits u v) u.length)=a := by
  have p := literal (Mark.waiting (job u v a) b) (u:=body u) (z:=streamEnd v) (b:=a) rfl
  rw [amount,span] at p
  rw [normalized]
  refine Eq.trans ?_ p
  congr 1
  · unfold letter depth;omega
  unfold address wire zero port stage shift ticks total depth Shell.base Shell.distance
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.site
  omega

theorem one (u v : Bits) (a b : Bool) :
    run (code.row (input u v (!a) b)) (letter u.length)=
    Recurrent.toggle (run (code.row (input u v a b)) (letter u.length))
      (address (nbits u v) u.length) := by
  have h := shared (w:=job u v a) (z:=job u v (!a)) b (by rw [amount,amount])
  rw [amount] at h
  have z := swapped (u:=body u) (v:=streamEnd v) (b:=a)
    (Mark.waiting (job u v a) b) (Mark.waiting (job u v (!a)) b) (amount u v a) h
  rw [span] at z
  rw [normalized,normalized,
    show letter u.length=196+39*depth u.length by unfold letter depth;omega,z]
  apply congrArg (Recurrent.toggle _)
  unfold address wire zero port stage shift ticks total depth Shell.base Shell.distance
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.site
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
