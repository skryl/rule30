import Rule30.TagRelayApexSirenRead
import Rule30.TagRelayApexSirenClampCheck
import Rule30.RecurrentWrite

/-! Clear the received head while it is still in flight. The same
one-site clamp on every input suppresses precisely the marked write.
The unmarked writes and all other transitions retain their output. -/
namespace Rule30.TagRelay.Apex.Siren.Clamp
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)
open Recurrent (toggle)

variable {x y : Row} {i j : Nibble} {q : Nat}

def edit (x : Row) (q : Nat) := toggle (run x 16992) (165+↑q)

theorem single (x : Row) (q : Nat) (s : Int) :
    edit x q s≠run x 16992 s ↔ s=165+↑q := Recurrent.toggle_one _ _ _

/-- Only a local certificate for the altered message is needed. All
the forwarding before and after it is independent of the bit chosen. -/
theorem forward (g : Ready x (step.issue spins y) i)
    (h : ∀{z w : Row}, LeftEq z (Land.supply w) →
      Has z 0 38 (message i ^^^ (1 <<< q)) →
        Ready (view (run z 260) (-109)) w j) :
    Ready (run (edit x q) 388) y (phase j spins) := by
  have r := received g
  have a : LeftEq (view (edit x q) 165) (Land.supply (carry spins y)) := by
    intro s l
    rw [view,edit,toggle,if_neg (by omega)]
    exact r.1 s l
  have e : toggle (view (run x 16992) 165) (0+↑q)=view (edit x q) 165 := by
    funext s
    simp [toggle,view,edit]
  have b := Recurrent.changed r.2 q
  rw [e] at b
  have c := Home.Sixteen.Ready.after (k:=spins) (y:=y) (h a b)
  have f : Home.Sixteen.orbit (view (run (view (edit x q) 165) 260) (-109)) spins=
      run (edit x q) 388 := by
    funext s
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,
      view,view,view,spins]
    congr 1 <;> omega
  rwa [f] at c


def clear (x : Row) : Row := fun j => if j=180 then false else run x 16992 j
def result (i : Nibble) := if i=sourceOne then zero else move i

theorem head_high (i : Nibble) (h : i∈labels) :
    expected i 15=true ↔ i∈[Siren.start,ordinary,sourceOne] := by decide +revert +kernel

theorem changed (g : Ready x (step.issue spins y) i) (h : i∈labels) :
    Ready (run (clear x) 388) y (result i) := by
  have a : run x 16992 180=expected i 15 := congrFun (values g) 15
  cases b : expected i 15 with
  | false =>
    have c : clear x=run x 16992 := by
      funext r
      rw [clear]
      split
      · subst r;exact (a.trans b).symm
      rfl
    have d : i≠sourceOne := by
      intro e;subst i;revert b;decide +kernel
    rw [c,←run_add,result,if_neg d]
    exact step.returned (k:=spins) (y:=y) g
  | true =>
    have d := (head_high i h).mp b
    have c : clear x=edit x 15 := by
      funext r
      rw [clear,edit,toggle,show (165:Int)+↑(15:Nat)=180 by decide]
      split
      · subst r;rw [a,b];rfl
      rfl
    have e : phase (alternate i) spins=result i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at d
      rcases d with rfl|rfl|rfl <;> decide +kernel
    rw [c,←e]
    exact forward g (received_edit d)

theorem selective (i : Nibble) : result i≠move i ↔ i=sourceOne := by decide +revert +kernel

def erase (x : Row) := clear (run x visit)
def resume (x : Row) := run (erase x) 388

theorem source (g : Prepared x Siren.start) :
    run x 34372 180=true ∧
    (∀j,erase x j≠run x 34372 j ↔ j=180) ∧
    Prepared (run x 34760) queued ∧ Prepared (resume x) zero := by
  have p : Prepared (run x visit) sourceOne := ready g 1
  have e := (values (launch p))
  have h : run (run x visit) 16992 180=true := by
    have d : run (run x visit) 16992 180=expected sourceOne 15 := congrFun e 15
    rw [d];decide +kernel
  have a : run (run x visit) 16992=run x 34372 := (run_add x visit 16992).symm
  rw [a] at h
  refine ⟨h,?_,ready g 2,?_⟩
  · intro j
    rw [erase,clear,a]
    split
    · subst j;simp [h]
    simp [*]
  exact changed (launch p) (by decide)

theorem refuses (g : Prepared x Siren.start) (dense : Bool) (t : Nat) :
    ¬Beacon.found false dense (resume x) t := rejects (source g).2.2.2 (by decide) dense t

end Rule30.TagRelay.Apex.Siren.Clamp
