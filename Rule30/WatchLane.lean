import Rule30.WatchPolicy

/-!
After the unit update, the computed mode chooses which physical
cell carries the independent output, at every later pair of passes.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Gates (Op result)
open Store.Banks (Tagged)

variable {x : Nat} {g h : Op} {a b m q : Bool}

theorem pair (e : Tagged x m q) (k : Nat) :
    Tagged (pass (pass x)) m q ∧ Gap (seed (k,x)) 8 (seed (k,pass (pass x))) := by
  refine ⟨by simpa [pass] using e.step.step,?_⟩
  exact run_lift (t:=2) (x:=x) (by
    rw [safe,commands,List.replicate_succ,List.replicate_succ,Store.Replay.legal,
      Store.Replay.legal,e.signals.1,e.step.signals.1];rfl) k

theorem cycle (e : Tagged x m q) (k r : Nat) :
    ∃ y, Tagged y m q ∧ Gap (seed (k,x)) (8*r) (seed (k,y)) := by
  induction r generalizing x with
  | zero => exact ⟨x,e,Gap.refl _⟩
  | succ r ih =>
    obtain ⟨s,f⟩ := pair e k
    obtain ⟨y,v,t⟩ := ih s
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨y,v,f.trans t⟩

def sign (s : Row) (k : Nat) (m q : Bool) :=
  s (7+↑(7*k))=m ∧ s (3+↑(7*k))=(m || q) ∧ s (8+↑(7*k))=(!m || q)

private theorem read_tick (k x i : Nat) :
    run (seed (k,x)) 1 (1+↑(7*k+(i+1)))=(tick false x).testBit (i+1) := by
  rw [run,run,Rule30.step,
    show (1:Int)+↑(7*k+(i+1))-1=1+↑(7*k+i) by omega,
    show (1:Int)+↑(7*k+(i+1))+1=1+↑(7*k+(i+2)) by omega,tick_next]
  simp only [seed,raw,payload]

theorem signals (e : Tagged x m q) (k : Nat) :
    seed (k,x) (5+↑(7*k))=m ∧ sign (run (seed (k,x)) 1) k m (!q) := by
  obtain ⟨_,b,c,d,r⟩ := e.signals
  rw [sign,show (5:Int)+↑(7*k)=1+↑(7*k+4) by omega,
    show (7:Int)+↑(7*k)=1+↑(7*k+(5+1)) by omega,
    show (3:Int)+↑(7*k)=1+↑(7*k+(1+1)) by omega,
    show (8:Int)+↑(7*k)=1+↑(7*k+(6+1)) by omega]
  exact ⟨(payload k x 4).trans b,(read_tick k x 5).trans c,
    (read_tick k x 1).trans d,(read_tick k x 6).trans r⟩

theorem loop (p : present x g h a b) (k n : Nat) :
    let u := result g a b
    let v := result h a b
    let s := seed (k+u.toNat,x)
    run s (120+8*n) (5+↑(7*k))=(!u) ∧
    sign (run s (121+8*n)) k (!u) (!v) ∧ sign (run s (125+8*n)) k (!u) v := by
  obtain ⟨e,t⟩ := handoff p k
  obtain ⟨y,z,a⟩ := cycle e k n
  have l : Gap (seed (k,y)) 4 (seed (k,pass y)) :=
    run_lift (t:=1) (x:=y) (by
      rw [safe,commands,List.replicate_succ,Store.Replay.legal,z.signals.1]
      rfl) k
  dsimp only
  rw [show 121+8*n=120+8*n+1 by omega,show 125+8*n=120+8*n+4+1 by omega,
    run_add _ _ 1,run_add _ (120+8*n+4) 1,run_add _ (120+8*n) 4,(t.trans a).eq,l.eq]
  obtain ⟨i,j⟩ := signals z k
  exact ⟨i,j,by simpa [pass] using (signals z.step k).2⟩

end Rule30.Watched.Control.Edge.Policy
