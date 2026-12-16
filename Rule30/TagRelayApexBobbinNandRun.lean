import Rule30.TagRelayApexBobbinNandClock

/-! One common periodic exterior for four literal binary Bobbin
inputs. The two records are selected at physically separate sites. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile.Fir (view view_run)
open HiddenTile.Birch (Exterior Returns)
open HiddenTile.Ivy.Fifo (config line)
open ForwardLoom.Bobbin (source)

theorem returns (a b : Bool) : Returns (view (input a b) (-1)) 468 visit := by
  have h := accepted (installed (fun _ => false) a b)
  have g := ready h 1
  rw [Nat.mul_one] at g
  intro j l
  rw [view_run,view_run,run_add,view,view]
  exact (g.base _ (by omega)).trans (h.base _ (by omega)).symm

theorem exterior :
    ∃a p,0<p ∧ a+p≤1+2^(2*(468+visit)) ∧ Exterior (input false false) a p := by
  obtain ⟨a,p,l,u,s⟩ := (returns false false).exterior (by decide)
  refine ⟨a+1,p,l,?_,?_⟩
  · rw [show a+1+p=1+(a+p) by omega]
    exact Nat.add_le_add_left u 1
  intro k
  have h := s k
  rw [view,view,show (-1:Int)+(-1-↑(a+k+p))= -1-↑(a+1+k+p) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at h
  exact h

/-- Index 2 selects Y in the first record. Index 6 selects X in the second. -/
def encoder (u p : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => input false false (-1-↑(u+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑u
  data w := List.ofFn fun i : Fin (u+214) =>
    input (w[2]?.getD false) (w[6]?.getD false) (-↑u+↑i.val)

private theorem blank (n : Nat) : (⟨[false],by decide⟩ : Period).read n=false := by
  simp [Period.read]

theorem encoded {u p : Nat} (l : 0<p) (e : Exterior (input false false) u p) (a b : Bool) :
    (encoder u p l).row (initial a b)=input a b := by
  have h : (initial a b)[2]?.getD false=a ∧ (initial a b)[6]?.getD false=b := by
    cases a <;> cases b <;> decide
  funext j
  rw [Encoding.row]
  simp only [encoder,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(u+(-↑u-j-1).toNat)=j by omega]
    apply Classical.byContradiction
    intro z
    have := (independent (fun _ => false) false false a b j).mp z
    omega
  split
  · rw [show -(↑u:Int)+↑(j- -↑u).toNat=j by omega,h.1,h.2]
  rw [input,board,if_neg (by omega),if_neg (by omega)]
  exact blank _

theorem encoding : ∃e : Encoding,∀a b : Bool,e.row (initial a b)=input a b := by
  obtain ⟨a,p,l,_,s⟩ := exterior
  exact ⟨encoder a p l,encoded l s⟩

theorem physical : ∃e : Encoding,∀a b : Bool,
    let w := initial a b
    let x := e.row w
    (∀c d : Bool,∀j : Int,x j≠e.row (initial c d) j ↔ (j=205 ∧ a≠c) ∨ (j=200 ∧ b≠d)) ∧
    simulation.Rel (CTS.initial source w) x ∧
    (∀m,(∀r,r<m → line source w r≠[]) →
      decode (run x (time m))=config source w m ∧
      (detector.fires (run x (time m)) ↔ line source w m=[])) ∧
    (∀t,detector.fires (run x t) ↔ ¬(a=true ∧ b=true) ∧ ∃k,t=468+visit*(count a b+k)) ∧
    (Halts CTS.next CTS.halted (CTS.initial source w) ↔ detector.eventually x) ∧
    (detector.eventually x ↔ ¬(a=true ∧ b=true)) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun a b => ?_⟩
  dsimp only
  rw [h]
  have g := installed (fun _ => false) a b
  refine ⟨?_,starts g,exact g,schedule g,correct g,nand g⟩
  intro c d j
  rw [h]
  exact independent _ a b c d j

end Rule30.TagRelay.Apex.Bobbin.Nand
