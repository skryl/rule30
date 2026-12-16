import Rule30.DoubleRelayBobbinWeaveLeading
import Rule30.DoubleRelayBobbinWeaveOrder

/-! The global instruction chooses between two physical writes
of the recurring leading one. Both commands are present at the same
offsets in every intermediate generation, and exactly one fires. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix.Pulse
open HiddenTile.Ivy.Fifo (Word line config)
open QueueRun (Reads AtLetter source time pivotTime script)
set_option Elab.async false
set_option maxRecDepth 1500
set_option maxHeartbeats 4000000

def cue (p : Bool) := if p then 47 else 3
def headWord (p : Bool) := middle (machine.route p true)
def production (b : Bool) := if b then letter true else []

def block (p : Bool) (i : Nat) (b : Bool) :=
  (headWord p).take i++b::(headWord p).drop (i+1)

theorem early (p : Bool) :
    headWord p=block p 3 (!p) ∧ ((headWord p).take 3).length=3 ∧
    (source machine).rules (Code.shift (p:=source machine) (slot p) 3)=production (!p) := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem late (p : Bool) :
    headWord p=block p 47 p ∧ ((headWord p).take 47).length=47 ∧
    (source machine).rules (Code.shift (p:=source machine) (slot p) 47)=production p := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem busy (p : Bool) :
    47<(headWord p).length ∧
    ((headWord p).take (cue p+1)).length=cue p+1 ∧
    Code.emit (p:=source machine) (slot p) ((headWord p).take (cue p+1))=letter true := by
  cases p <;> decide +kernel

def marker (w : Word) (k : Nat) := pivotTime machine (true::w) k

theorem material (w : Word) (k : Nat) :
    ∃z,middle (script machine (true::w) k)=headWord (control false (true::w) k)++z := by
  obtain ⟨v,e⟩ := leading_tape false w k
  change (machine.state (false,true::w) k).2=true::v at e
  rw [QueueRun.script,stream,e,List.flatMap_cons,middle,List.flatMap_append]
  exact ⟨_,rfl⟩

theorem before_return (w : Word) (k : Nat) : marker w k+47<time machine (true::w) (k+1) := by
  obtain ⟨z,h⟩ := material w k
  rw [marker,QueueRun.finish,h,List.length_append]
  have := (busy (control false (true::w) k)).1
  omega

theorem available (w : Word) (k i : Nat) (b : Bool)
    (h : let p := control false (true::w) k
         headWord p=block p i b ∧ ((headWord p).take i).length=i ∧
           (source machine).rules (Code.shift (p:=source machine) (slot p) i)=production b) :
    Reads machine (true::w) (marker w k+i) b (production b) := by
  obtain ⟨z,a⟩ := material w k
  let p := control false (true::w) k
  have v : config (source machine) (input (true::w)) (marker w k)=
      ⟨slot p,(headWord p).take i++b::((headWord p).drop (i+1)++z)⟩ := by
    rw [h.1] at a
    rw [marker,QueueRun.pivotVisit,pivot,a,block,List.append_assoc,List.cons_append]
    rfl
  have q := QueueRun.after_word v
  rw [h.2.1,h.2.2] at q
  exact q

theorem produced (w : Word) (k : Nat) :
    let p := control false (true::w) k
    let t := marker w k
    Reads machine (true::w) (t+3) (!p) (production (!p)) ∧
    Reads machine (true::w) (t+47) p (production p) ∧
    line (source machine) (input (true::w)) (t+(cue p+1))=
      (middle (script machine (true::w) k)).drop (cue p+1)++letter true ∧
    AtLetter machine (true::w) (k+1) 0 true := by
  let p := control false (true::w) k
  obtain ⟨v,e⟩ := leading_tape false w (k+1)
  have d : (machine.state (false,true::w) (k+1)).2=[]++true::v := e
  refine ⟨available w k _ _ (early p),available w k _ _ (late p),?_,QueueRun.input_visit d⟩
  obtain ⟨z,a⟩ := material w k
  have l := (busy p).2.1
  have g : (middle (script machine (true::w) k)).take (cue p+1)=(headWord p).take (cue p+1) := by
    rw [a,List.take_append_of_le_length]
    rw [List.length_take] at l
    change cue p+1≤(headWord p).length
    omega
  let r := (middle (script machine (true::w) k)).drop (cue p+1)
  have h : config (source machine) (input (true::w)) (marker w k)=
      ⟨slot p,(headWord p).take (cue p+1)++r⟩ := by
    rw [marker,QueueRun.pivotVisit,pivot,←g]
    simp only [r,List.take_append_drop]
    rfl
  have q := Code.passBy (p:=source machine) (slot p) ((headWord p).take (cue p+1)) r
  rw [l,(busy p).2.2] at q
  change (iterateSource CTS.next (CTS.initial _ _) (marker w k+(cue p+1))).tape=_
  rw [Code.plus,←config,h,q]

end Rule30.DoubleRelay.Bobbin.Weave.Prefix.Pulse
