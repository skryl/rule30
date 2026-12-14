import Rule30.WatchStaggerSeed

/-!
A fixed receiver selects a digit and loads it into the accumulator.
The same receiver works for another pair of words reached by a
one-site change made arbitrarily many crossings earlier.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store
open Quarter (Prefix)

def route := [9,5,12,1,4,15,5,2,4,1,0,1,3,3,3,3]
def send := true::plan route
def output (x : Nat) := feed send x >>> 1

theorem send_time : send.length=88 := by decide +kernel

def alternate (u : Bool) : Nat := if u then 0x7781e64d5e else 0x42c3b6729e
def Other (x : Nat) (u : Bool) := x%2^39=alternate u

private def next (cap : Nat) (p : Prefix) (c : Bool) : Prefix :=
  let n := p.width
  let s := Banks.expand n c p.data
  if s.length≤cap then ⟨n,s⟩
  else ⟨n-1,Banks.compact (s.map (· % 2^(n-1)))⟩

private theorem include_next {p : Prefix} {x : Nat} (h : p.has x) (c : Bool) (cap : Nat) :
    (next cap p c).has (tick c x) := by
  have a := Banks.expanded (n:=p.width) (s:=p.data) h c
  simp only [next]
  split
  · exact a
  apply Banks.covered
  apply List.mem_map.mpr
  refine ⟨_,a,?_⟩
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _))

private def check (cap : Nat) (q : Bool) : List Bool → Prefix → Bool
  | [],p => decide (13≤p.width) && p.data.all (fun z => Replay.fits z q)
  | c::cs,p => decide (0<p.width) && (c || p.data.all (fun i => !i.testBit 0)) &&
      check cap q cs (next cap p c)

private theorem sound {p : Prefix} {x cap : Nat} {q : Bool} (bits : List Bool)
    (h : p.has x) (a : check cap q bits p=true) :
    allowed bits x=true ∧ ∃ z, Match (feed bits x) z 13 ∧ Replay.fits z q=true := by
  induction bits generalizing p x with
  | nil =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    exact ⟨rfl,_,(initial x p.width).restrict a.1,a.2 _ h⟩
  | cons c cs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    have b : (c || !x.testBit 0)=true := by
      rw [initial x p.width 0 a.1.1]
      cases e : c
      · have i := a.1.2
        rw [e,Bool.false_or,List.all_eq_true] at i
        exact i _ h
      rfl
    rw [allowed,b,Bool.true_and,feed]
    exact ih (include_next h c cap) a.2

private def limit (a u v : Bool) : Nat :=
  if a then if u then if v then 4 else 3 else if v then 7 else 5
  else if u then if v then 3 else 4 else if v then 8 else 3

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 10000 in
private theorem primary : ∀ a u v : Bool,
    check (limit a u v) (if a then v else u) send ⟨43,[pattern a u v]⟩=true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem secondary : ∀ u : Bool,
    check (if u then 4 else 7) u send ⟨39,[alternate u]⟩=true := by
  decide +kernel

variable {x : Nat} {a u v : Bool}

private theorem load_output {cap : Nat} {p : Prefix} (h : p.has x)
    (c : check cap u send p=true) (cs : List Nat) :
    Held (output x) u ∧ Gap (launchBits (send++plan cs) x) 88 (input cs (output x)) := by
  obtain ⟨l,z,b,f⟩ := sound _ h c
  obtain ⟨e,w⟩ := Replay.sound b f
  have j := execute l (plan cs)
  rw [send_time] at j
  refine ⟨w,?_⟩
  rw [input,output,low e]
  exact j

theorem Word.decode (h : Word x a u v) (cs : List Nat) :
    Held (output x) (if a then v else u) ∧
    Gap (launchBits (send++plan cs) x) 88 (input cs (output x)) :=
  load_output (x:=x) (p:=⟨43,[pattern a u v]⟩) (List.mem_singleton.mpr h) (primary _ _ _) cs

theorem Other.decode (h : Other x u) (cs : List Nat) :
    Held (output x) u ∧ Gap (launchBits (send++plan cs) x) 88 (input cs (output x)) :=
  load_output (x:=x) (p:=⟨39,[alternate u]⟩) (List.mem_singleton.mpr h) (secondary _) cs

end Rule30.Watched.Control.Twelve.Stagger
