import Rule30.TagRelayPermitRun

/-! A periodic appendant program has a single pair of background words
for all initial queues. Only the eleven sites at the station vary. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open HiddenTile.Birch (Returns Exterior)

variable {p : Script} {n s a d : Nat}

theorem Repeated.exterior (h : Repeated p n s) :
    ∃a d,0<d ∧ a+d≤1+2^(2*(period*n+period*s)) ∧ Exterior (deck p 0) a d := by
  let x := pack (deck p 0) 0
  have z : Ready x p 0 0 := initial _ _
  have r : Returns (view x (-1)) (period*n) (period*s) := by
    intro j l
    have u := (z.after (n+s)).base (-1+j) (by omega)
    have v := (z.after n).base (-1+j) (by omega)
    rw [Nat.zero_add,h.same] at u
    rw [Nat.zero_add] at v
    rw [Fir.view_run,Fir.view_run,view,view,←Nat.mul_add]
    exact u.trans v.symm
  obtain ⟨b,d,l,u,e⟩ := r.exterior (Nat.mul_pos (by decide) h.1)
  refine ⟨b+1,d,l,by omega,fun k => ?_⟩
  have q := e k
  rwa [view,view,show (-1:Int)+(-1-↑(b+k+d))= -1-↑(b+1+k+d) by omega,
    show (-1:Int)+(-1-↑(b+k))= -1-↑(b+1+k) by omega,
    z.base _ (by omega),z.base _ (by omega)] at q

def install (p : Script) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => deck p 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun j : Fin (a+11) =>
    if j.val<a then deck p 0 (-↑a+↑j.val)
    else (data (entry (Queue.input w))).testBit (j.val-a)

theorem loaded (l : 0<d) (e : Exterior (deck p 0) a d) (w : List Bool) :
    Ready ((install p a d l).row w) p 0 (Queue.input w) := by
  constructor
  · intro j hj
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
  intro j hj
  have u : width (entry (Queue.input w))≤11 := (by decide : ∀i : Value,width (entry i)≤11) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑j:Int)- -↑a).toNat-a=j by omega]

def Common (e : Encoding) :=
  ∀w u j,e.row w j≠e.row u j → 0≤j ∧ j<11

theorem periodic (h : Repeated p n s) :
    ∃e : Encoding,Common e ∧ ∀w,Ready (e.row w) p 0 (Queue.input w) := by
  obtain ⟨a,d,l,_,r⟩ := h.exterior
  refine ⟨install p a d l,?_,loaded l r⟩
  intro w u j g
  by_cases b : j<0
  · exact False.elim (g (((loaded l r w).base _ b).trans ((loaded l r u).base _ b).symm))
  refine ⟨by omega,?_⟩
  apply Decidable.byContradiction
  intro q
  apply g
  rw [Encoding.row,Encoding.row]
  simp only [install,List.length_ofFn]
  rw [if_neg (by omega),if_neg (by omega),dif_neg (by omega),dif_neg (by omega)]

end Rule30.TagRelay.Permit
