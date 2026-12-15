import Rule30.ForwardLoomBendQueue

/-! For fixed station geometry and an ultimately periodic command
stream, a single finite patch and common periodic tails represent
both possible launches. The switch is the only differing cell. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile
open HiddenTile.Twig (Feed)
open HiddenTile.Willow (Slot)
open HiddenTile.Ivy (period)
open HiddenTile.Birch (Exterior)

variable {f : Feed} {a p : Nat} {x : Row} {u : Nat} {i : Slot}

theorem Starts.west (g : Starts x u f i) (k : Nat) (j : Int) (l : j≤0) :
    run x (u+period*k) j=Ivy.supply f k (j-16856) := by
  have h := Ivy.Aligned.returned g.1 k (j-16856) (by omega)
  rw [Ivy.machine,Fir.view_run,Fir.view,show (16856:Int)+(j-16856)=j by omega,Nat.zero_add] at h
  rw [run_add]
  exact h

theorem Starts.exterior (g : Starts x u f i) (r : Ivy.Repeats f a p) :
    ∃v d,0<d ∧ v+d≤2^(2*(u+period*a+period*p)) ∧ Exterior x v d := by
  have h : Birch.Returns x (u+period*a) (period*p) := by
    intro j l
    rw [show u+period*a+period*p=u+period*(a+p) by rw [Nat.mul_add,Nat.add_assoc],
      g.west _ _ l,g.west _ _ l,r.same]
  exact h.exterior (Nat.mul_pos (by decide) r.1)

def edge (n : Nat) := 16876+10*(n+2)-9+26

variable (n : Nat) (q : Bool) (f : Feed)

theorem one (j : Int) : board n q false f j≠board n q true f j ↔ j=16876+sender n+11 := by
  rw [board,board,line,line,Fir.view,Fir.view,switch]
  omega

theorem stable (b : Bool) (j : Int) (h : j≠16876+sender n+11) :
    board n q false f j=board n q b f j := by
  cases b
  · rfl
  exact Classical.byContradiction (fun e => h ((one n q f j).mp e))

theorem east (b : Bool) (j : Int) (l : ↑(edge n)≤j) :
    board n q b f j=(tile false).testBit ((j-↑(edge n)).toNat%26) := by
  have h : (edge n:Int)=16876+sender n+26 := by unfold edge sender Phase.start;omega
  rw [←stable _ _ _ _ _ (by omega),board,line,Fir.view,install,
    if_neg (by unfold inlet Phase.lip;omega)]
  change idle n _=_
  rw [shifted _ _ (by unfold inlet Phase.lip;omega),lane,
    show ((-16876+j-sender n)%26).toNat=(j-↑(edge n)).toNat%26 by omega]
  rfl

def code (v d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => board n q false f (-1-↑(v+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨List.ofFn (fun i : Fin 26 => (tile false).testBit i.val),
    by rw [List.length_ofFn];decide⟩
  start _ := -↑v
  data w := List.ofFn fun i : Fin (v+edge n) =>
    board n q (w.head?.getD false) f (-↑v+↑i.val)

theorem rows {v d : Nat} (l : 0<d) (h : Exterior (board n q false f) v d) (w : List Bool) :
    (code n q f v d l).row w=board n q (w.head?.getD false) f := by
  funext j
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(v+(-↑v-j-1).toNat)=j by omega]
    apply stable
    unfold sender Phase.start;omega
  split
  · rw [show -(↑v:Int)+↑(j- -↑v).toNat=j by omega]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [east _ _ _ _ _ (by omega),show (j- -↑v).toNat-(v+edge n)=(j-↑(edge n)).toNat by omega]

theorem periodic (r : Ivy.Repeats f a p) :
    ∃e : Encoding,∀w,e.row w=board n q (w.head?.getD false) f := by
  obtain ⟨v,d,l,_,h⟩ := (start n q false f).exterior r
  exact ⟨code n q f v d l,rows n q f l h⟩

theorem reserve (m : Nat) :
    ∃e : Encoding,
    (∀j,e.row [false] j≠e.row [true] j ↔ j=16876+sender n+11) ∧
    Ivy.Cyclic (run (e.row [true])) (setup n) (period*(m+2)) ∧
    ∀b t,listen (run (e.row [b])) t ↔
      b=false ∧ ∃k,t=setup n+period*k+24616 ∧ m+1≤k := by
  obtain ⟨e,h⟩ := periodic n true _ (Ivy.Fifo.cyclic (Ivy.Fifo.Reserve.program m))
  refine ⟨e,?_⟩
  simp only [h]
  exact Reserve.both n m

end Rule30.ForwardLoom.Bend.Intake
