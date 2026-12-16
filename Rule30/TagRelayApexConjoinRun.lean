import Rule30.TagRelayApexConjoinRead

/-! Literal adjacent inputs on one pair of periodic exteriors.
Unclocked detections occur exactly for the two-high input from
the 22nd command onward. -/
namespace Rule30.TagRelay.Apex.Conjoin
open HiddenTile.Fir (view view_run)
open HiddenTile.Birch (Exterior Returns)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)

theorem returns (a b : Bool) : Returns (view (input a b) (-1)) 234 169672 := by
  have h := armed (fun _ => false) a b
  have g := periodic h
  intro j l
  rw [view_run,view_run,run_add,view,view]
  exact (g.base _ (by omega)).trans (h.base _ (by omega)).symm

theorem exterior :
    ∃a p,0<p ∧ a+p≤1+2^(2*(234+169672)) ∧ Exterior (input false false) a p := by
  obtain ⟨a,p,l,u,s⟩ := (returns false false).exterior (by decide)
  refine ⟨a+1,p,l,?_,?_⟩
  · rw [show a+1+p=1+(a+p) by omega]
    exact Nat.add_le_add_left u 1
  intro k
  have h := s k
  rw [view,view,show (-1:Int)+(-1-↑(a+k+p))= -1-↑(a+1+k+p) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at h
  exact h

def encoder (u p : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => input false false (-1-↑(u+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑u
  data w := List.ofFn fun i : Fin (u+114) =>
    input (w[0]?.getD false) (w[1]?.getD false) (-↑u+↑i.val)

private theorem blank (n : Nat) : (⟨[false],by decide⟩ : Period).read n=false := by
  simp [Period.read]

theorem encoded {u p : Nat} (l : 0<p) (e : Exterior (input false false) u p) (a b : Bool) :
    (encoder u p l).row [a,b]=input a b := by
  funext j
  rw [Encoding.row]
  simp only [encoder,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(u+(-↑u-j-1).toNat)=j by omega]
    apply Classical.byContradiction
    intro h
    have := (single (fun _ => false) false false a b j).mp h
    omega
  split
  · rw [show -(↑u:Int)+↑(j- -↑u).toNat=j by omega]
    rfl
  have h : 114≤j := by omega
  rw [input,board,Port.seed,if_neg (by omega),if_neg (by omega)]
  exact blank _

theorem encoding : ∃e : Encoding,∀a b : Bool,e.row [a,b]=input a b := by
  obtain ⟨a,p,l,_,s⟩ := exterior
  exact ⟨encoder a p l,encoded l s⟩

theorem physical : ∃e : Encoding,∀a b : Bool,
    let y := run (e.row [a,b]) 234
    (∀n,read y n=line source (pair a b) n) ∧
    ∀dense t,Beacon.found false dense y t ↔
      a=true ∧ b=true ∧ ∃n,22≤n ∧ t=clock n+2109 := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun a b => ?_⟩
  rw [h]
  refine ⟨(live (fun _ => false) a b).1,?_⟩
  intro dense t
  rw [input,(live (fun _ => false) a b).2]
  simp only [and_iff]
  cases a <;> cases b <;> simp [and_comm]

end Rule30.TagRelay.Apex.Conjoin
