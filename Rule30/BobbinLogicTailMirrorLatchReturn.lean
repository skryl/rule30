import Rule30.BobbinLogicTailMirrorLatchArray

/-! At each intermediate return the same descendants carry the
register values. Replacing one marker at that point only changes
its descendants at the next return. No controller needs reloading. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends convert realizes)
open Action (act below rep)
set_option Elab.async false

theorem restrict {x y v w : Tape} {i n : Nat}
    (h : Sends (rep x n) v (rep y n) w) (e : x.length=y.length) (l : i≤n) :
    Sends (rep x i) v (rep y i) (below v (rep x i)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have t := h.1
  rw [rep.add,rep.add,Action.extend] at t
  have r : (act v (rep x i)).length=(rep y i).length := by
    rw [Action.length]
    clear l t h
    induction i with
    | zero => rfl
    | succ i ih => rw [rep,rep,List.length_append,List.length_append,ih,e]
  exact ⟨(List.append_inj t r).1,rfl⟩

def gaps (n i : Nat) : Layout → Tape
  | [] => []
  | (b,v)::t => cell (flip i b)++
      below (convert (depart n) (entry n) v) (depart i)++gaps n i t

def visible (n i : Nat) (u : Tape) (t : Layout) :=
  below (convert (entry n) (entry n) u) (entry i)++gaps n i t++
    below (convert (entry n) (back n) []) (entry i)

theorem gapsAt (n i : Nat) (l : i≤n) (t : Layout) :
    Sends (entry i) (slots n t) (entry i) (gaps n i t) := by
  induction t with
  | nil => exact Sends.empty _
  | cons h t ih =>
    obtain ⟨b,v⟩ := h
    have e := (widths n).2.1.trans (widths n).1.symm
    exact ((repeated i b).join (restrict (realizes _ _ v e) rfl l)).join ih

theorem snapshot (n i : Nat) (l : i≤n) (u : Tape) (t : Layout) :
    turns ⟨1,install n u t⟩ (3*i)=⟨1,visible n i u t⟩ := by
  have e := (widths n).1.trans (widths n).2.2.symm
  have g : Sends (entry i) (install n u t) (back i) (visible n i u t) :=
    ((restrict (realizes (entry n) _ u rfl) rfl l).join (gapsAt n i l t)).join
      (restrict (realizes _ _ [] e) rfl l)
  have h := Scale.closes (p:=1) (q:=1) (a:=install n u t) (i:=entry i)
    (by rw [g.1,rotate])
  rwa [g.2,(widths i).1] at h

theorem suffixRun (n i : Nat) (l : i≤n) (u : Tape) (t : Layout) :
    turns ⟨1,visible n i u t⟩ (3*(n-i))=⟨1,u++contents n t⟩ := by
  rw [←snapshot n i l,←turns.add,show 3*i+3*(n-i)=3*n by omega,run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
