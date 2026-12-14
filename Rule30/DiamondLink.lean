import Rule30.DiamondSignal

/-!
One self-sustaining orbit. The first conditional rewrite occurs in
every instruction. Replacing its high output alone affects the
nonlinear low update, then the following controller, at every later
instruction. Replacing just the returned low value also changes all
those controllers.
-/
namespace Rule30.Diamond
open Forward (put)

def Follow (r : Row) (j : Int) (c : Bool) :=
  ∀ k : Nat,
    run r (clock k) (j+index k+73)=c ∧
    run r (clock k+47) (j+index k+46)=false ∧
    run r (clock k+47) (j+index k+47)=c ∧
    run r (clock k+48) (j+index k+47)=c

variable {r : Row} {j : Int} {c : Bool}

theorem forever (h : Ready r j c constant) : Follow r j c := by
  intro k
  have a := along h k
  rw [stays] at a
  obtain ⟨_,v,e,_⟩ := old a
  have u := (written a).2
  rw [← run_add] at v e u
  have ev : updated c (skip constant k 0).2=c := by cases c <;> rfl
  rw [ev] at u
  exact ⟨read a,v,e,u⟩

theorem fresh (h : Ready r j true constant) (v : Bool) :
    assign r j false v=put (run r 48) (j+47) v := by
  have e : run r 48 (j-41)=false := (written h).1
  have same : put (run r 48) (j-41) false=run r 48 := by
    funext i
    rw [put]
    split
    · rename_i hpos
      rw [hpos,e]
    rfl
  rw [assign,same]

theorem high_response (h : Ready r j true constant) (v : Bool) :
    let q := put (run r 48) (j+47) v
    run q 61 (j+20)=(!v) ∧ run q 62 (j+21)=v ∧
      Ready (run q 240) (j-148) v constant := by
  dsimp only
  rw [← fresh h]
  have u := after_pair h false v
  rw [show route true false (!(rewrite true false v))=v by cases v <;> rfl] at u
  exact ⟨(active h v false).1,(active h v false).2.1,u⟩

theorem low_response (h : Ready r j true constant) (z : Bool) :
    Ready (run (put (run r 110) (j+21) z) 178) (j-148) z constant := by
  have u := after_last h z
  rw [show route true (constant 0).1 z=z by cases z <;> rfl] at u
  exact u

theorem entry_constant (k : Nat) :
    Ready (entry constant true k) (index k) true constant := by
  have h := orbit constant true k
  rw [stays] at h
  exact h

def high_trial (k : Nat) (v : Bool) :=
  put (run (seed constant true) (clock k+48)) (index k+47) v

def low_trial (k : Nat) (z : Bool) :=
  put (run (seed constant true) (clock k+110)) (index k+21) z

theorem chain (k : Nat) (v z : Bool) :
    run (high_trial k v) 61 (index k+20)=(!v) ∧
    run (high_trial k v) 62 (index k+21)=v ∧
    Follow (run (high_trial k v) 240) (index (k+1)) v ∧
    Follow (run (low_trial k z) 178) (index (k+1)) z := by
  obtain ⟨a,b,d⟩ := high_response (entry_constant k) v
  have g := low_response (entry_constant k) z
  rw [high_trial,low_trial,run_add,run_add,show index (k+1)=index k-148 by unfold index;omega]
  exact ⟨a,b,forever d,forever g⟩

def marked (k : Nat) (v : Bool) := alter constant k (false,v)

theorem one_site (k : Nat) (v : Bool) :
    seed (marked k v) true=put (seed constant true) (ray k-1) v := by
  rw [marked,loaded,write]
  have e : put (seed constant true) (ray k-89) false=seed constant true := by
    funext i
    rw [put]
    split
    · rename_i eq
      rw [eq,(base constant true k).2.1];rfl
    rfl
  rw [e]

theorem single (k : Nat) (v : Bool) :
    run (seed (marked k v) true) (clock k+48)=high_trial k v := by
  rw [marked,at_write,stays,show updated true v=v by cases v <;> rfl,
    fresh (entry_constant k),high_trial,run_add]
  rfl

theorem propagated (k : Nat) (v : Bool) :
    let r := seed (marked k v) true
    run r (clock k+109) (index k+20)=(!v) ∧
    run r (clock k+110) (index k+21)=v ∧
    Follow (run r (clock (k+1))) (index (k+1)) v := by
  dsimp only
  rw [show clock k+109=clock k+48+61 by omega,
    show clock k+110=clock k+48+62 by omega,
    show clock (k+1)=clock k+48+240 by unfold clock;omega,
    run_add _ (clock k+48),run_add _ (clock k+48),run_add _ (clock k+48),single]
  have a := chain k v v
  exact ⟨a.1,a.2.1,a.2.2.1⟩

end Rule30.Diamond
