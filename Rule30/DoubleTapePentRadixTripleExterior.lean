import Rule30.DoubleTapePentRadixTripleHead

/-! Every single-site experiment admits a finite input block with
shared periodic exteriors. The block is sampled at the contact, so
the physical run itself requires no preparations or interventions. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Birch (Exterior)
open Fir (view)
open Hub (replace)

def original := pack (Station.deck (stream rules) 0) 0
theorem original_live : Live original := Station.initial _ _

theorem repeats : Station.Repeats (stream rules) 0 3 :=
  ⟨by decide,fun k _ => congrArg control (periodic k)⟩

theorem west {a d : Nat} (h : Exterior (Station.deck (stream rules) 0) a d) (t : Nat) :
    Exterior (run original t) (a+t) d := by
  intro k
  let j : Int := -1-↑(a+t+k)
  have z : run (view original (-↑d)) t j=run original t j := by
    apply light_cone
    intro i _ q
    have u : i< -↑a := by unfold j at q;omega
    rw [view,original,pack,pack,if_pos (by omega),if_pos (by omega)]
    have w := h (-i-1-↑a).toNat
    rw [show (-1:Int)-↑(a+(-i-1-↑a).toNat+d)= -↑d+i by omega,
        show (-1:Int)-↑(a+(-i-1-↑a).toNat)=i by omega] at w
    exact w
  rw [Fir.view_run,view,show -(↑d:Int)+j= -1-↑(a+t+k+d) by unfold j;omega] at z
  exact z

theorem east (t : Nat) (j : Int) (l : ↑t+11≤j) : run original t j=false := by
  have a : run original t j=run (fun _ => false) t j := by
    apply light_cone
    intro k q _
    rw [original,pack,if_neg (by omega)]
    have h : data (entry 0)<2^11 := by decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have z (r : Nat) (i : Int) : run (fun _ => false) r i=false := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih => rw [run,Rule30.step,ih,ih,ih];rfl
  exact a.trans (z _ _)

def encode (y : Row) (site : Int) (a d t : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => y (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (t+11+a) =>
    if -↑a+(↑i.val:Int)=site then w.head?.getD false else y (-↑a+↑i.val)

theorem common {y : Row} {a d t : Nat} {site : Int} (l : 0<d)
    (h : Exterior y a d) (z : ∀j : Int,↑t+11≤j → y j=false)
    (lo : 0≤site) (hi : site<↑t+11) (b : Bool) :
    (encode y site a d t l).row [b]=replace y site b := by
  funext j
  rw [Encoding.row,replace]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega,if_neg (by omega)]
  split
  · rw [show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
    rfl
  rw [if_neg (by omega),z j (by omega)]
  simp [Period.read]

theorem fixed (t : Nat) (site : Int) (lo : 0≤site) (hi : site<↑t+11) :
    ∃e : Encoding,∀b,e.row [b]=replace (run original t) site b := by
  obtain ⟨a,d,l,_,h⟩ := repeats.exterior
  exact ⟨_,common l (west h t) (east t) lo hi⟩

theorem Port.experiment (p : Port) (m : Nat) :
    ∃e : Encoding,
      (∀j,e.row [!p.old] j≠e.row [p.old] j ↔ j=p.site) ∧
      Quiet (e.row [p.old]) ∧ Alarm (e.row [!p.old]) p.date := by
  have a : 0≤p.site := by cases p <;> decide
  have z : p.site<↑p.time := by cases p <;> decide
  obtain ⟨e,h⟩ := fixed (period*(base m)+p.time) _ a (by omega)
  have eq : e.row [p.old]=p.plain original m := by
    rw [h,run_add]
    change replace (p.plain original m) p.site p.old=_
    funext j
    rw [replace]
    split
    next l => rw [l,original_live.active]
    rfl
  have ch : e.row [!p.old]=p.flip original m := by rw [h,run_add];rfl
  refine ⟨e,?_⟩
  rw [eq,ch]
  exact ⟨original_live.one m p,original_live.plain m p,original_live.alarm m p⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
