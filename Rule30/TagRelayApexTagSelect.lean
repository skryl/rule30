import Rule30.TagRelayApexTag
import Rule30.TagRelayApexTagSelectCheck
import Rule30.RecurrentWrite

/-! One bit of a print message controls the append on input 11011.
The same edit leaves all other fifteen print results unchanged. -/
namespace Rule30.TagRelay.Apex.Tag.Select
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

theorem received (g : Ready x (Print.finish.issue spins y) i) :
    LeftEq (view (run x 16992) 165) (Print.supply (carry spins y)) ∧
    Has (view (run x 16992) 165) 0 38 (message i) := by
  have h := message_at (y:=Print.supply (carry spins y)) g (far spins)
  rwa [show 3522+10*distance spins=16992 by decide,
    show (distance spins:Int)-1182=165 by decide] at h

theorem bit (g : Ready x (Print.finish.issue spins y) i) (l : q<38) :
    run x 16992 (165+↑q)=(message i).testBit q := by
  have h := (received g).2 _ l
  rw [view,Int.zero_add] at h
  exact h.symm

/-- Only a local certificate for the altered message is needed. All
the forwarding before and after it is independent of the bit chosen. -/
theorem forward (g : Ready x (Print.finish.issue spins y) i)
    (h : ∀{z w : Row}, LeftEq z (Print.supply w) →
      Has z 0 38 (message i ^^^ (1 <<< q)) →
        Ready (view (run z 260) (-109)) w j) :
    Ready (run (edit x q) 388) y (phase j spins) := by
  have r := received g
  have a : LeftEq (view (edit x q) 165) (Print.supply (carry spins y)) := by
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

theorem changed (g : Ready x (Print.finish.issue spins y) i) :
    Ready (run (edit x 12) 388) y (if i=15 then 6 else move 2 i) := by
  have h := forward (q:=12) (j:=alternate i) g received_edit
  have p : ∀v : Nibble, phase (alternate v) spins=(if v=15 then 6 else move 2 v) :=
    by decide +kernel
  rwa [p] at h

theorem selective (i : Nibble) :
    (if i=15 then (6 : Nibble) else move 2 i) ≠ move 2 i ↔ i=15 := by
  decide +revert +kernel

theorem omitted (g : Ready x (Print.finish.issue spins y) 15) :
    run x 16992 177=false ∧
    Ready (run x visit) y 10 ∧
    Ready (run (toggle (run x 16992) 177) 388) y 6 ∧
    tape 15=true::tape 6 ∧ tape 10=tape 6++bits "011" := by
  have u := bit (q:=12) g (by decide)
  have v := Print.finish.returned g
  have w := changed g
  rw [if_pos rfl] at w
  exact ⟨u,v,w,rfl,rfl⟩

/-- Re-use a complete three-visit cycle on the same western half-line. -/
theorem repeated (n : Nat) : Stream.tape program (n+3)=Stream.tape program n := by
  have eq (r k : Nat) : Stream.take program (r+3) k=Stream.take program r k := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      have p : program (r+3)=program r := by unfold program;rw [same]
      rw [Stream.take,Stream.take,p,show r+3+1=r+1+3 by omega,ih]
  funext s
  rw [Stream.tape,Stream.tape,Stream.prefixRow,Stream.prefixRow,eq]

theorem entry (g : Prepared x i) :
    Ready (run x 34760) (Print.finish.issue spins (Stream.tape program 0)) (position i 2) := by
  have h := ready g 2
  rwa [show visit*2=34760 by decide,show step 2=Print.finish by rfl,repeated 0] at h

theorem lap (g : Prepared x i) :
    Prepared (run x 52140) (position i 3) := by
  have h := Stream.resume (p:=program) g 3
  rw [clock,show visit*3=52140 by decide,repeated 0] at h
  exact h

theorem every (g : Prepared x i) (p : position i 3=i) (m : Nat) :
    Prepared (run x (52140*m)) i := by
  induction m with
  | zero => rw [Nat.mul_zero,run];exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add]
    have a := lap ih
    rwa [p] at a

theorem switch (g : Prepared x 10) (m : Nat) :
    run x (52140*m+51752) 177=false ∧
    Prepared (run x (52140*(m+1))) 10 ∧
    Prepared (run (toggle (run x (52140*m+51752)) 177) 388) 6 := by
  have p : position 10 3=10 := by decide +kernel
  have u := entry (every g p m)
  rw [show position 10 2=15 by decide +kernel] at u
  have a := omitted u
  rw [show 52140*m+51752=52140*m+34760+16992 by omega,
    run_add _ (52140*m+34760),run_add _ (52140*m)]
  exact ⟨a.1,every g p (m+1),a.2.2.1⟩

end Rule30.TagRelay.Apex.Tag.Select
