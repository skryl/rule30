import Rule30.ForwardLoomBobbinClashBank

/-! Raw Y/B blocks and a fixed substitution on X/Y input both run
the independent comparisons. Every failed run settles to an exact
period at individual command resolution. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clash
open HiddenTile.Ivy.Fifo (Word line table)

def blocks (w : Word) : Word := w.flatMap fun b => if b then B else Y

def bit (b : Bool) : Word :=
  if b then [false,true,false,false,false,false] else [true,false,false,false,false,false]

def tags (w : Word) : Word := w.flatMap bit ++ Depth.tail

def Mounted (w : Word) (k : Nat) (ps : List Test) :=
  turns (scan 0 w) k=⟨0,nums (seed ps)⟩

theorem install (u : Word) : scan 0 (blocks u)=⟨0,nums u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [blocks,List.flatMap_cons,←blocks,scan.append]
    have h : (scan 0 (if b then B else Y)).write=0 := by cases b <;> rfl
    rw [h,ih]
    cases b <;> rfl

theorem program (u : Word) : Fifo.count 1 (tags u)=⟨0,nums u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [tags,List.flatMap_cons,List.append_assoc,←tags,Fifo.count.append]
    have h : (Fifo.count 1 (bit b)).write=1 := by cases b <;> rfl
    rw [h,ih]
    cases b <;> rfl

theorem raw (ps : List Test) : Mounted (blocks (seed ps)) 0 ps := install _
theorem records (ps : List Test) : Mounted (load (tags (seed ps))) 2 ps := by
  rw [Mounted,transduction,program]

variable {w : Word} {k : Nat} {ps : List Test}

theorem Mounted.halt (g : Mounted w k ps) :
    (∃t,line source w t=[]) ↔ Passes ps := by
  rw [Fifo.halt,Depth.drop _ k,g,check]

theorem Mounted.replay (g : Mounted w k ps) (n : Nat) :
    read w (stamp w (k+n))=⟨0,row ps n⟩ := by
  rw [exact,turns.add,g,run]

theorem Mounted.queue (g : Mounted w k ps) (n : Nat) :
    line source w (stamp w (k+n+1))=children (row ps n) := by
  rw [stamp,produced,g.replay]

theorem width (u : Word) : (children (escaped u)).length=5*(escaped u).length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [escaped,List.map_cons,←escaped,children,List.flatMap_cons,←children,
        List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    cases b <;> rfl

theorem Mounted.size (g : Mounted w k ps) (n : Nat) (h : deadline ps<n) :
    (line source w (stamp w (k+n+1))).length=5*total ps := by
  rw [g.queue,result _ _ h,width,←result _ _ h,count _ _ h]

theorem Mounted.full (g : Mounted w k ps) (n : Nat) (h : deadline ps<n) :
    stamp w (k+(n+2)+1)=stamp w (k+n+1)+10*total ps := by
  have a : k+(n+2)+1=k+(n+1)+1+1 := by omega
  rw [a,stamp,g.size _ (by omega)]
  have b : stamp w (k+(n+1)+1)=stamp w (k+n+1)+5*total ps := by
    rw [stamp,Nat.add_assoc k n 1 |>.symm,g.size n h]
  rw [b]
  omega

/-- After the last comparison, 10 times the exact residual count is a
period of the ordinary queue, including between generation boundaries.
It need not be the least period. -/
theorem Mounted.period (g : Mounted w k ps) (n : Nat) (h : deadline ps<n) (u : Nat) :
    line source w (stamp w (k+n+1)+u+10*total ps)=
    line source w (stamp w (k+n+1)+u) := by
  induction u with
  | zero => rw [Nat.add_zero,←g.full _ h,g.queue,g.queue,stable ps _ h]
  | succ u ih =>
    have t (m : Nat) : table source (m+10*total ps)=table source m := by
      change [P,Y,X,[false],Z][(m+10*total ps)%5]! = [P,Y,X,[false],Z][m%5]!
      rw [show (m+10*total ps)%5=m%5 by omega]
    rw [←Nat.add_assoc,show stamp w (k+n+1)+u+1+10*total ps=
        stamp w (k+n+1)+u+10*total ps+1 by omega,
        HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,ih,t]

theorem lastCells (xs : List Nat) (j : Nat) : cells xs j j≠[] := by
  induction j generalizing xs with
  | zero => exact List.cons_ne_nil _ _
  | succ j ih => rw [cells];exact ih _

theorem lastDue (ps : List Test) (a : ps≠[]) : ∃p∈ps,p.due=deadline ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [deadline]
    by_cases h : deadline ps≤p.due
    · exact ⟨p,List.mem_cons_self,(Nat.max_eq_left h).symm⟩
    have b : ps≠[] := by intro e;subst ps;exact h (Nat.zero_le _)
    obtain ⟨v,c,d⟩ := ih b
    exact ⟨v,List.mem_cons_of_mem _ c,d.trans (Nat.max_eq_right (by omega)).symm⟩

theorem Mounted.last (g : Mounted w k ps) (a : ps≠[]) :
    line source w (stamp w (k+deadline ps+1))≠[] := by
  rw [g.queue,children]
  intro e
  have empty : row ps (deadline ps)=[] := by
    cases c : row ps (deadline ps) with
    | nil => rfl
    | cons r rs =>
      rw [c] at e
      have b : ∀d : Digit,birth d≠[] := by decide
      exact False.elim (b r (List.flatMap_eq_nil_iff.mp e _ List.mem_cons_self))
  obtain ⟨p,c,d⟩ := lastDue ps a
  have h : cells p.args p.due (deadline ps)=[] :=
    List.flatMap_eq_nil_iff.mp empty _ c
  rw [←d] at h
  exact lastCells _ _ h

/-- A nonempty family actually reaches its last deadline. The first
empty command on success is exactly the end of the next zero sweep. -/
theorem Mounted.emptyAt (g : Mounted w k ps) (a : ps≠[]) (t : Nat) :
    line source w t=[] ↔ Passes ps ∧ stamp w (k+deadline ps+2)≤t := by
  let m := stamp w (k+deadline ps+1)
  have b : stamp w (k+deadline ps+2)=m+(line source w m).length := rfl
  constructor
  · intro e
    refine ⟨g.halt.mp ⟨t,e⟩,?_⟩
    by_cases h : t≤m
    · have f := blank w t (m-t) e
      rw [Nat.add_sub_of_le h] at f
      exact False.elim (g.last a f)
    rw [b]
    apply Nat.le_of_not_gt
    intro l
    have f := offset w _ [] m (t-m) (List.append_nil _).symm (by omega)
    rw [Nat.add_sub_of_le (by omega)] at f
    exact f.1 e
  rintro ⟨e,h⟩
  have f := g.size (deadline ps+1) (by omega)
  rw [(clear ps).mpr e,Nat.mul_zero,List.length_eq_zero_iff] at f
  exact (Nat.add_sub_of_le h) ▸ blank _ _ (t-stamp w (k+deadline ps+2)) f

theorem allBlocks (ps : List Test) :
    (∃t,line source (blocks (seed ps)) t=[]) ↔ Passes ps := (raw ps).halt

theorem allRecords (ps : List Test) :
    (∃t,line source (load (tags (seed ps))) t=[]) ↔ Passes ps := (records ps).halt

end Rule30.ForwardLoom.Bobbin.Fifo.Clash
