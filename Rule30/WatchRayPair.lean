import Rule30.WatchRayExit

/-!
A common read head sends one of the two generated words to a first
stationary 01. The other stays quiet forever. The Duet operation
following the head is the same fixed three-cycle in every example.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail

def finish : List Duet.Map := [Duet.act .cycle]

theorem finish_size : Duet.travel finish=132 ∧ Duet.duration finish=380 := by
  have a : Duet.program finish=[.cycle] := by decide +kernel
  unfold Duet.travel Duet.duration Duet.text
  rw [a]
  decide +kernel

def reader (n : Nat) (b : Bool) (budget : Nat) : Probe :=
  ⟨n,b,finish,[],budget+n+time (unit n b finish)⟩

def Report (z : Row) (t : Nat) (v : Bool) :=
  if v then First z t else ¬alarm.eventually z

def reply (n : Nat) (b : Bool) (x : Nat) := extra n b ^^ extract b (readout x n)

theorem output (n : Nat) (b : Bool) (k x : Nat) :
    Duet.first ((reader n b k).value x)=reply n b x := by
  have u : ∀ c, Duet.first (Duet.compute finish (position c))=c := by decide
  exact u _

theorem alarm_time {x k : Nat} {a : Program} (ok : legal a x=true) (fit : time a≤k)
    (n : Nat) (b : Bool) :
    let r := reader n b k
    Report (r.initial a x) (r.ready a+1) (reply n b (result a x)) := by
  have e : (reader n b k).elapsed a≤(reader n b k).budget := by
    simp only [Probe.elapsed,Probe.cmd,reader]
    omega
  have z := Probe.schedule e ok
  rw [output] at z
  cases f : reply n b (result a x) <;> rw [f] at z <;> exact z

def pre (d : Nat) : Nat → Program
  | 0 => []
  | k+1 => pre d k++program [invert d]

theorem duration_pre (d k : Nat) : time (pre d k)=k*(invert d).ticks ∧
    width (pre d k)=k*(invert d).span ∧ time (pre d k)%2=0 := by
  induction k with
  | zero => simp [pre,time,width]
  | succ k ih =>
    have t := (bounded [invert d]).2.1
    have z : time (program [invert d])=(invert d).ticks ∧
        width (program [invert d])=(invert d).span := by
      rw [←show duration [invert d]=time (program [invert d]) from rfl,
          ←show travel [invert d]=width (program [invert d]) from rfl,
          (sizes _ _).1,(sizes _ _).2]
      exact ⟨rfl,rfl⟩
    rw [pre,(plus _ _).1,(plus _ _).2,Nat.succ_mul,Nat.succ_mul]
    change time (program [invert d])%2=0 at t
    exact ⟨by rw [ih.1,z.1],by rw [ih.2.1,z.2],by omega⟩

theorem generated {s : Slot} {x : Nat} (h : s.pattern.has x) (d k : Nat) :
    legal (pre d k) x=true ∧ result (pre d k) x=data [invert d] x k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have u := execute [invert d] _ (visit h (invert d) k).1
    obtain ⟨_,_,_,f,g⟩ := join (pre d k) (program [invert d]) (fun _ => false) x
    rw [pre,f,g,ih.1,ih.2,u.1]
    exact ⟨rfl,rfl⟩

def Compare (d i j x : Nat) (r : Probe) :=
  let a := pre d i
  let c := pre d j
  let u := data [invert d] x i
  let v := data [invert d] x j
  r.patch u=r.patch v ∧
  run (r.initial a x) (time a)=r.initialAt u ∧
  run (r.initial c x) (time c)=r.initialAt v ∧
  ∃ q,Report (r.initial a x) (r.ready a+1) q ∧
    Report (r.initial c x) (r.ready c+1) (!q)

theorem compare {s : Slot} {x d i j n : Nat} {b : Bool} (h : s.pattern.has x)
    (e : Split (data [invert d] x i) (data [invert d] x j) n b) :
    Compare d i j x (reader n b (max (time (pre d i)) (time (pre d j)))) := by
  let k := max (time (pre d i)) (time (pre d j))
  let r := reader n b k
  obtain ⟨a,u⟩ := generated h d i
  obtain ⟨c,v⟩ := generated h d j
  have g := r.begins a
  have z := r.begins c
  rw [u] at g
  rw [v] at z
  have l := alarm_time (k:=k) a (Nat.le_max_left _ _) n b
  have m := alarm_time (k:=k) c (Nat.le_max_right _ _) n b
  rw [u] at l
  rw [v] at m
  have ne : reply n b (data [invert d] x i)≠reply n b (data [invert d] x j) :=
    fun t => e.2 (congrArg position t)
  have w : ∀ f g : Bool, f≠g → (!f)=g := by decide
  refine ⟨Probe.identical e.1,g,z,_,l,?_⟩
  rw [w _ _ ne]
  exact m

end Rule30.Watched.Control.Motion.Vault.Ray
