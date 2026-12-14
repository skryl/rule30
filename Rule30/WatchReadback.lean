import Rule30.WatchHandoff

/-!
The same release sequence reads both possible depths. It reports
on the independent output. Otherwise the new depth becomes a live
accumulator at site 2, with any following commands already waiting.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Store
open Store.Banks (Tagged)

def size (m : Bool) := if m then 27 else 13
def seeds (m q : Bool) := if m then (Banks.seeds true q).map block else Banks.seeds false q

variable {x : Nat} {m q : Bool}

theorem source (e : Tagged x m q) : begin x m%2^(size m)∈seeds m q := by
  cases m with
  | false => exact e.seeds
  | true =>
    change block x%2^27∈(Banks.seeds true q).map block
    rw [show block x%2^27=block (x%2^20) by unfold block;omega]
    exact List.mem_map_of_mem e.seeds

theorem checkedRun (e : Tagged x m q) (cs ps : List Nat) {test : Nat → Bool}
    (c : Banks.check (size m) test (plan cs) (seeds m q)=true) :
    Gap (launch (cs++ps) (begin x m)) (plan cs).length
      (launch ps (feed (plan cs) (begin x m))) ∧
    test (feed (plan cs) (begin x m)%2^(size m))=true := by
  rw [launch,show plan (cs++ps)=plan cs++plan ps by simp [plan]]
  exact Banks.certified _ _ (by cases m <;> decide) (source e) c

def ask : List Nat := [9,3,5,1]
def tail : List Nat := [0,0,1,0,5,3,3,3]
def release := ask++tail
def span (m : Bool) := if m then 45 else 22

private def watch (m : Bool) (x : Nat) :=
  if m then Replay.legal tail x && (feed (plan tail) x).testBit 0
  else x.testBit 0

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem positive : ∀ m : Bool,
    Banks.check (size m) (watch m) (plan ask) (seeds m true)=true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem negative : ∀ m : Bool,
    Banks.check (size m) (fun i => Replay.fits i m) (plan release) (seeds m false)=true := by
  decide +kernel

theorem found (h : Tagged x m true) (cs : List Nat) :
    First (launch (release++cs) (begin x m)) (span m) := by
  obtain ⟨i,j⟩ := checkedRun h ask (tail++cs) (positive m)
  rw [release,List.append_assoc]
  cases m with
  | false =>
    apply i.report
    rw [Control.gate]
    exact (initial _ 13 0 (by decide)).trans j
  | true =>
    let z := feed (plan ask) (begin x true)
    have a : Match z (z%2^27) (4+(plan tail).length) := initial z 27
    obtain ⟨p,f⟩ := Replay.transfer tail a
    rw [watch,if_pos rfl,Bool.and_eq_true] at j
    apply (i.trans (Replay.execute tail cs z (p.trans j.1))).report
    rw [Control.gate]
    exact (f _ (by decide)).trans j.2

def read (x : Nat) (m : Bool) := Replay.out release (begin x m)

theorem forwarded (h : Tagged x m false) (cs : List Nat) :
    Held (read x m) m ∧ Gap (launch (release++cs) (begin x m)) 45 (input cs (read x m)) := by
  obtain ⟨i,j⟩ := checkedRun h release cs (negative m)
  have r : 13≤size m := by cases m <;> decide
  have a : Match (feed (plan release) (begin x m))
      (feed (plan release) (begin x m)%2^(size m)) 13 :=
    (initial _ _).restrict r
  obtain ⟨u,v⟩ := Replay.sound a j
  refine ⟨v,?_⟩
  rw [input,read,Replay.out,low u]
  exact i

end Rule30.Watched.Control.Edge.Policy
