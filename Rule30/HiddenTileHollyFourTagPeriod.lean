import Rule30.HiddenTileHollyFourTagStart

/-! The two head-selected initial states have one shared pair of
periodic exteriors. The common finite part is an ordinary fixed row
prefix taken at contact. Its only input-dependent site is 2571. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station.Tag
open Birch (Exterior)
open Fir (view)
open Ivy.Fifo (Word line)

def base := pack (deck repeatN 0) 0
def start (b : Bool) := beginAt base b

theorem baseReady : Ready base repeatN 0 0 := initial repeatN 0

theorem west {a d : Nat} (h : Exterior (deck repeatN 0) a d) (b : Bool) :
    Exterior (start b) (a+64012) d := by
  intro k
  let j : Int := -1-↑(a+64012+k)
  have z : run (view base (-↑d)) 64012 j=run base 64012 j := by
    apply light_cone
    intro i _ q
    have u : i< -↑a := by unfold j at q;omega
    rw [view,base,pack,pack,if_pos (by omega),if_pos (by omega)]
    have w := h (-i-1-↑a).toNat
    rw [show (-1:Int)-↑(a+(-i-1-↑a).toNat+d)= -↑d+i by omega,
        show (-1:Int)-↑(a+(-i-1-↑a).toNat)=i by omega] at w
    exact w
  rw [Fir.view_run,view,show -(↑d:Int)+j= -1-↑(a+64012+k+d) by unfold j;omega] at z
  cases b
  · simp only [start,beginAt,Bool.false_eq_true,if_false,patch,Hub.replace,
      if_neg (show (-1:Int)-↑(a+64012+k+d)≠2571 by omega),
      if_neg (show (-1:Int)-↑(a+64012+k)≠2571 by omega)]
    exact z
  exact z

theorem east (b : Bool) (j : Int) (l : 64023≤j) : start b j=false := by
  have a : run base 64012 j=run (fun _ => false) 64012 j := by
    apply light_cone
    intro k q _
    rw [base,pack,if_neg (by omega)]
    have h : data (entry 0)<2^11 := by decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have z (r : Nat) (i : Int) : run (fun _ => false) r i=false := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [z] at a
  cases b
  · simp [start,beginAt,patch,Hub.replace,show j≠2571 by omega,a]
  exact a

def encode (y : Row) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => y (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (64023+a) =>
    if -↑a+(↑i.val:Int)=2571 then !(w.head?.getD false)
    else y (-↑a+↑i.val)

theorem common {a d : Nat} (l : 0<d) (h : Exterior (start true) a d) (b : Bool) :
    (encode (start true) a d l).row (seed b)=start b := by
  have same (j : Int) (q : j≠2571) : start true j=start b j := by
    cases b
    · exact Decidable.byContradiction fun r => q ((oneCell baseReady j).mp r)
    rfl
  have ei : start b 2571=(!b) := input baseReady b
  have ea := east b
  generalize start true=y at h same ⊢
  generalize start b=z at same ei ea ⊢
  funext j
  rw [Encoding.row]
  simp only [encode]
  simp only [List.length_ofFn]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega]
    exact same _ (by omega)
  split
  · rw [show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
    split
    next r =>
      subst j
      exact ei.symm
    next r => exact same _ r
  rw [ea j (by omega)]
  simp [Period.read]

theorem fixed : ∃e : Encoding,∀b,e.row (seed b)=start b := by
  have r : Repeats repeatN 0 1 := ⟨by decide,fun _ _ => rfl⟩
  obtain ⟨a,d,l,_,h⟩ := r.exterior
  exact ⟨encode (start true) (a+64012) d l,common l (west h true)⟩

theorem experiment :
    ∃e : Encoding,
      (∀j,e.row (seed true) j≠e.row (seed false) j ↔ j=2571) ∧
      ∀b,let x := e.row (seed b)
        x 2571=(!b) ∧ switched.Rel (CTS.initial program (seed b)) x ∧
        (∀k,read (run x 5525) k=line program (seed b) (k+1)) ∧
        (Halts CTS.next CTS.halted (CTS.initial program (seed b)) ↔ detector.eventually x) := by
  obtain ⟨e,h⟩ := fixed
  refine ⟨e,fun j => ?_,fun b => ?_⟩
  · rw [h,h];exact oneCell baseReady j
  rw [h]
  exact ⟨input baseReady b,.inl ⟨base,b,baseReady,rfl,rfl⟩,remaining baseReady b,
    correct baseReady b⟩

end Rule30.HiddenTile.Holly.Home.Four.Station.Tag
