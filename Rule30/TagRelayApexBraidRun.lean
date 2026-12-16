import Rule30.TagRelayApexBraidCut

/-! The opening is a finite patch on common periodic exteriors.
Every raw pair selects its own full Bobbin tape. Only 00 empties.
After X or Y a single cleared generated daughter can change this
outcome at arbitrarily late visits. -/
namespace Rule30.TagRelay.Apex.Braid
open HiddenTile.Fir (view view_run)
open HiddenTile.Birch (Exterior Returns)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)

theorem returns (a b : Bool) : Returns (view (input a b) (-1)) 346 88018 := by
  have h := armed (fun _ => false) a b
  have g := periodic h
  intro j l
  rw [view_run,view_run,run_add,view,view]
  exact (g.base _ (by omega)).trans (h.base _ (by omega)).symm

theorem exterior :
    ∃a p,0<p ∧ a+p≤1+2^(2*(346+88018)) ∧ Exterior (input false false) a p := by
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
  data w := List.ofFn fun i : Fin (u+163) =>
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
  have h : 163≤j := by omega
  rw [input,board,Port.seed,if_neg (by omega),if_neg (by omega)]
  exact blank _

theorem encoding : ∃e : Encoding,∀a b : Bool,e.row [a,b]=input a b := by
  obtain ⟨a,p,l,_,s⟩ := exterior
  exact ⟨encoder a p l,encoded l s⟩

theorem role_empty (s : Role) (n : Nat) :
    role s n=8 ↔ s=8 ∨ s=0 ∧ 5≤n := by
  have h : ∀k : Fin 5,∀r : Role,(advance k r=8 ↔ r=8 ∨ k=4 ∧ r=0) ∧
      (advance k r=0 ↔ k≠4 ∧ r=0) := by decide +kernel
  suffices (role s n=8 ↔ s=8 ∨ s=0 ∧ 5≤n) ∧
      (role s n=0 ↔ s=0 ∧ n<5) from this.1
  induction n with
  | zero => simp [role]
  | succ n ih =>
    rw [role,(h _ _).1,(h _ _).2,ih.1,ih.2]
    have z : slot n=4 ↔ n%5=4 := Fin.ext_iff
    by_cases hs : s=0
    · subst s
      simp [ne_eq,z]
      omega
    simp [hs]

theorem drained (s : Role) (n : Nat) :
    queue s n=[] ↔ s=8 ∨ s=0 ∧ 5≤n := by
  have e : ∀k : Fin 5,∀r : Role,contents k r=[] ↔ r=8 := by decide +kernel
  rw [←identity,e,role_empty]

theorem physical : ∃e : Encoding,∀a b : Bool,
    let y := run (e.row [a,b]) 346
    (∀n,read y n=line source [false,a,b,false,false] n) ∧
    ∀dense t,Beacon.found false dense y t ↔
      a=false ∧ b=false ∧ ∃n,5≤n ∧ t=clock n+2109 := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun a b => ?_⟩
  rw [h]
  refine ⟨(live (fun _ => false) a b).1,?_⟩
  intro dense t
  rw [input,alarm (armed (fun _ => false) a b)]
  simp only [drained]
  cases a <;> cases b <;> simp [entry,and_comm]

theorem contrast {x : Row} (g : Prepared x 1) (m : Nat) (dense : Bool) (t : Nat) :
    let y := Cut.daughter x m
    (¬Beacon.found false dense (run y 88018) t) ∧
    (Beacon.found false dense (Cut.finish y) t ↔ ∃n,t=clock n+2109) := by
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := Cut.feedback g m
  dsimp only
  rw [alarm u,alarm v]
  simp [drained]

end Rule30.TagRelay.Apex.Braid
