import Rule30.CyclicScanBobbinSyncAssemble
import Rule30.CyclicScanBobbinClockExact
import Rule30.CyclicScanBobbinCircuitUniversal

/-! A single absolute source command works for every assignment to any finite list of Boolean functions. At that command each output is in its own literal site. The clock-versus-drain switch is therefore a fixed-time one-site effect. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type}

def date (gs : Program ι) := 5*(panel gs).pins.length + (panel gs).charge
def board (σ : ι → Bool) (gs : Program ι) := tape σ (panel gs).pins

theorem appointment (σ : ι → Bool) (gs : Program ι) :
    stamp (board σ gs) (4*depth gs+2+1)=date gs := by
  rw [consumed,board,scanned,size,←paid,(installed gs σ).2,date]

theorem atEntry (σ : ι → Bool) (gs : Program ι) :
    read (board σ gs) (stamp (board σ gs) (4*depth gs+2))=
      ⟨0,pending 0 (evaluate σ gs)++List.replicate (gs.length%5) 3⟩ :=
  actual (installed gs σ).1

theorem phaseZero (σ : ι → Bool) (gs : Program ι) : phase (date gs)=0 := by
  have h := congrArg State.write (atEntry σ gs)
  rw [read,scan.write,←stamp,appointment] at h
  exact h

theorem written (σ : ι → Bool) (gs : Program ι) :
    line source (board σ gs) (date gs)=literal (evaluate σ gs) := by
  rw [←appointment σ,stamp,produced,atEntry]
  change children (pending 0 (evaluate σ gs) ++ List.replicate (gs.length%5) 3)=_
  rw [children,List.flatMap_append,←children,←children,folded,trailing,literal,evaluate,
    List.length_map]

theorem later (σ : ι → Bool) (gs : Program ι) (k : Nat) :
    line source (board σ gs) (date gs+k)=line source (literal (evaluate σ gs)) k := by
  simpa only [Nat.zero_add] using
    follows (d:=0) (y:=literal (evaluate σ gs)) (phaseZero σ gs) (written σ gs) k

theorem continued (σ : ι → Bool) (gs : Program ι) (k : Nat) :
    line source (board σ gs) (date gs+(15*gs.length+gs.length%5)+k)=
      line source (evaluate σ gs) (gs.length+k) := by
  have e := literalFuture (evaluate σ gs) k
  rw [literalWidth,evaluate,List.length_map] at e
  rw [Nat.add_assoc,later]
  exact e

theorem functions (n : Nat) (fs : List ((Fin n → Bool) → Bool)) :
    ∃x : Board (Fin n), ∃t, ∀σ, line source (tape σ x) t=literal (fs.map (fun f => f σ)) ∧
      ∀k,line source (tape σ x) (t+(15*fs.length+fs.length%5)+k)=
        line source (fs.map (fun f => f σ)) (fs.length+k) := by
  let gs := translate n fs
  refine ⟨(panel gs).pins,date gs,fun σ => ?_⟩
  have u : gs.length=fs.length := List.length_map _
  have h := written σ gs
  rw [show evaluate σ gs=_ from translated n fs σ] at h
  refine ⟨h,fun k => ?_⟩
  have p := continued σ gs k
  rw [u,show evaluate σ gs=_ from translated n fs σ] at p
  exact p

open Clock42 (contact control controlled)

theorem singleSite (g : Formula ι) :
    ∃u v : Word,u.length=64 ∧ ∀σ,
      line source (board σ (control g)) (date (control g))=u++[g.value σ]++v ∧
      ∀k, (line source (board σ (control g)) (date (control g)+k)=[] ↔
        g.value σ=false ∧ 3620≤k) := by
  obtain ⟨u,v,h,f⟩ := Clock42.site
  refine ⟨u,v,h,fun σ => ⟨?_,fun k => ?_⟩⟩
  · rw [written,controlled,(f _).1]
  rw [later,controlled,Clock42.timed]

theorem returns (g : Formula ι) (σ : ι → Bool) (h : g.value σ=true) (k : Nat) :
    line source (board σ (control g)) (date (control g)+(2650+k))=
      line source (board σ (control g)) (date (control g)+(1800+k)) := by
  rw [later,later,controlled,h,Clock42.live]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
