import Rule30.PentaKeelVeto

/-! One unedited growing trajectory. At any generated command k>0,
changing its one raw cell makes exactly the next k+1 head samples
low and leads to the first positive external date. -/
namespace Rule30.Penta.Keel.Double
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def table : CTS.Program where
  size := 1
  positive := by decide
  rules _ := [true,true]

def input : Word := [true]
def row := strip.row input

private theorem more (k : Nat) :
    List.replicate k true++[true,true]=List.replicate (k+2) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,ih,List.replicate_succ (n:=k+2)]

theorem queue (k : Nat) : line table input k=List.replicate (k+1) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ] at ih
    rw [Veil.update _ _ _ _ _ ih]
    exact more k

theorem live (k : Nat) : line table input k≠[] := by
  rw [queue,List.replicate_succ];simp

theorem never : ¬detects table row := by
  rw [row,stripSource]
  exact fun ⟨k,h⟩ => live k h

theorem count (k : Nat) : visit table input k=ready 1+3*k := by
  rw [visit,queue,List.length_replicate,show input.length=1 by rfl];omega

theorem heads (k : Nat) :
    bit row (walk table row (ready 1+3*k))=true := by
  rw [←count]
  change sample table (strip.row input) _=_
  rw [record _ (installed _),reads _ _ k (live k),queue,List.replicate_succ]
  rfl

theorem late (k : Nat) : arrival table input k<arrival table input (k+1) := by
  rw [arrival,arrival,track _ (installed _),track _ (installed _)]
  exact laterVisit table input (by rw [count,count];omega) (before table input _ (live _))

def rest (k : Nat) := invert (line table input k)

theorem draining (k i : Nat) (l : i≤k+1) :
    line (shift table k) (rest k) i=List.replicate (k+1-i) false := by
  induction i with
  | zero =>
    rw [show line (shift table k) (rest k) 0=rest k from rfl,rest,invert,queue,
      List.map_replicate]
    rfl
  | succ i ih =>
    have g := ih (by omega)
    rw [show k+1-i=k+1-(i+1)+1 by omega,List.replicate_succ] at g
    rw [Veil.update _ _ _ _ _ g,Veil.issue]
    simp

theorem surviving (k i : Nat) (l : i<k+1) :
    line (shift table k) (rest k) i≠[] := by
  rw [draining k i (by omega),Ne,List.replicate_eq_nil_iff];omega

theorem elapsed (k i : Nat) (l : i≤k+1) : span table k (rest k) i=i := by
  rw [span,draining k i l,List.length_replicate,rest,invertLength,queue,List.length_replicate]
  omega

def veto (k : Nat) := intervention table input k
def trace (k : Nat) := follow table (veto k) (arrival table input k)

theorem lows (k i : Nat) (l : i<k+1) : veto k (trace k i)=false := by
  have e := control table input k (live k) i (surviving k i l)
  change veto k (trace k (span table k (rest k) i))=
      (line (shift table k) (rest k) i).head?.getD false at e
  rw [elapsed k i (by omega),draining k i (by omega),
    show k+1-i=k-i+1 by omega,List.replicate_succ] at e
  exact e

theorem first (k i : Nat) (l : i≤k+1) :
    alarm (trace k i)=true ↔ i=k+1 := by
  obtain ⟨a,h⟩ := swapped table input k (live k)
  have x := (project table h a i (fun j v => surviving k j (by omega))).2.1
  change alarm (trace k (span table k (rest k) i))=
    done (issued (invert input) (k+i) (line (shift table k) (rest k) i)) at x
  rw [elapsed k i l,draining k i l] at x
  rw [x]
  by_cases g : i=k+1
  · rw [g,Nat.sub_self,List.replicate_zero]
    simp [issued,cipher,done,service]
  rw [show k+1-i=k-i+1 by omega,List.replicate_succ]
  simp [issued,cipher,done,service,g]

end Rule30.Penta.Keel.Double
