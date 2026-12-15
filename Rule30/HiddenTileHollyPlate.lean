import Rule30.HiddenTileHollyPins

/-! The same western installation serves every input.
Only the literal tape sites 72, 73 and 78 can vary. -/
namespace Rule30.HiddenTile.Holly.Home.Direct

open Queue (input)
open Fir (view)
open Birch (Returns Exterior)

def install (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => row f 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+84) => row f (input w) (-↑a+↑i.val)

def Pins (e : Encoding) :=
  ∀w v j,e.row w j≠e.row v j ↔
    (j=72 ∧ w[0]?.getD false≠v[0]?.getD false) ∨
    (j=73 ∧ w[1]?.getD false≠v[1]?.getD false) ∨
    (j=78 ∧ w[2]?.getD false≠v[2]?.getD false)

variable {x : Row} {f : Feed} {i : Value} {n p a d : Nat}

theorem exterior (h : Repeats f n p) : ∃a d,0<d ∧ Exterior (row f 0) a d := by
  have r : Returns (view (row f 0) (-1)) (156+period*n) (period*p) := by
    intro j l
    rw [Fir.view_run,Fir.view_run,view,view,Nat.add_assoc,←Nat.mul_add,run_add,run_add _ 156]
    have g := (mounted f 0).after
    rw [period,g.returned (n+p) _ (by omega),g.returned n _ (by omega),Nat.zero_add,Nat.zero_add,h.same]
  obtain ⟨a,d,l,_,z⟩ := r.exterior (Nat.mul_pos (by decide) h.1)
  refine ⟨a+1,d,l,fun k => ?_⟩
  have e := z k
  rwa [view,view,show (-1:Int)+(-1-↑(a+k+d))= -1-↑(a+1+k+d) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at e

theorem material (l : 0<d) (e : Exterior (row f 0) a d)
    (w : List Bool) (j : Int) (u : j<84) :
    (install f a d l).row w j=row f (input w) j := by
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega,
      row,row,if_pos (by omega),if_pos (by omega)]
  rw [dif_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]

theorem loaded (l : 0<d) (e : Exterior (row f 0) a d) (w : List Bool) :
    Ready ((install f a d l).row w) f (input w) := by
  constructor
  · intro j b
    rw [view,material l e _ _ (by omega)]
    exact (mounted f (input w)).base _ b
  intro j b
  rw [view,material l e _ _ (by omega)]
  exact (mounted f (input w)).word _ b

theorem literal (l : 0<d) (e : Exterior (row f 0) a d) : Pins (install f a d l) := by
  intro w v j
  by_cases a1 : j=72
  · rw [a1,(loaded l e w).read.1,(loaded l e v).read.1]
    simp
  by_cases a2 : j=73
  · rw [a2,(loaded l e w).read.2.1,(loaded l e v).read.2.1]
    simp
  by_cases a3 : j=78
  · rw [a3,(loaded l e w).read.2.2,(loaded l e v).read.2.2]
    simp
  simp only [a1,a2,a3,false_and,false_or,iff_false,ne_eq]
  intro u0
  apply u0
  by_cases r : j<84
  · rw [material l e _ _ r,material l e _ _ r,row,row]
    split
    · rfl
    have u (i : Value) : (raw i).testBit (j-72).toNat=(2876:Nat).testBit (j-72).toNat :=
      (bits i).2.2.2 ⟨(j-72).toNat,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by dsimp only;omega)
    rw [u,u]
  rw [Encoding.row,Encoding.row]
  simp only [install,List.length_ofFn]
  rw [if_neg (by omega),if_neg (by omega),dif_neg (by omega),dif_neg (by omega)]

theorem installation (h : Repeats f n p) :
    ∃e : Encoding,Pins e ∧ ∀w,Ready (e.row w) f (input w) := by
  obtain ⟨a,d,l,g⟩ := exterior h
  exact ⟨install f a d l,literal l g,loaded l g⟩

end Rule30.HiddenTile.Holly.Home.Direct
