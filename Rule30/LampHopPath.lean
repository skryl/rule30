import Rule30.LampHopWrite

/-!
A trip tests a command on site five, a later write on a distant
site, then a new command at the same receiver. Change either of
the two earlier cells independently and run the ordinary rule.
-/
namespace Rule30.Quick.LampHop
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {x n m t k : Nat} {b : Bool}

theorem round (h : Ready x) (t : Nat) :
    run (row x) t=run (row (go x (t/8))) (t%8) := by
  rw [go_eq,←h.round,←run_add,show 8*(t/8)+t%8=t by omega]

theorem readyGo (h : Ready x) (n : Nat) : Ready (go x n) := by
  rw [go_eq];exact h.stable n

theorem travel (h : Ready x) (l : n/8<m/8) (c : safe (go x (n/8)) (n%8) k b)
    (q : Ready (stored (go x (n/8)) (n%8) k b)) :
    run (set (run (row x) n) (1+↑k) b) (m-n)=
      run (row (go (stored (go x (n/8)) (n%8) k b) (m/8-n/8-1))) (m%8) := by
  rw [round h n,show m-n=8-n%8+(8*(m/8-n/8-1)+m%8) by omega,
    run_add,write (readyGo h _) (by omega) c,run_add (row (stored _ _ _ _)),
    q.round,go_eq (stored _ _ _ _)]

namespace Trip
variable (s : Trip)

def send (u : Row) (a : Bool) := run (set (run u s.start) 5 a) s.distance

def path (u : Row) (a b : Bool) :=
  run (set (s.send u a) s.site b) (s.finish-s.relay)

def natural (u : Row) (a : Bool) := run (s.send u a) (s.finish-s.relay)

variable {s : Trip}

theorem launch (h : Ready x) (p : s.Real x) (a : Bool) :
    s.send (row x) a=run (row (s.outward x a)) (s.relay%8) := by
  have r := p.2.1 a
  have k := travel (n:=s.start) (m:=s.relay) (k:=4) h p.1.2.2.1 r.1 r.2.1.1
  rw [show s.relay-s.start=s.distance by unfold relay;omega] at k
  exact k

theorem arrival (h : Ready x) (p : s.Real x) {a b : Bool} (c : s.Case x a b) :
    s.path (row x) a b=run (row (s.arrive x a b)) (s.finish%8) := by
  have f : Ready (s.outward x a) := readyGo (p.2.1 a).2.1.1 _
  have q := c.2.2.1
  have l := p.1.2.2.2
  rw [path,site,launch h p,show s.finish-s.relay=
      8-s.relay%8+(8*(s.finish/8-s.relay/8-1)+s.finish%8) by omega,run_add,
      write f (by omega) c.2.1]
  change run (row (s.returnWord x a b)) _=_
  rw [run_add,q.round,arrive,go_eq]

/-- Both commands are genuinely changed in the unedited run.
Each comparison begins with that run up to the first assignment.
The new command depends only on the value at the remote site, in
all four comparisons. -/
structure Feedback (s : Trip) (u : Row) : Prop where
  order : s.Order
  firstOld : run u (s.start-1) 5=(!s.first)
  first : Command (run u s.start) (s.start%8) s.first
  relayOld : run u (s.relay-1) s.site=false
  written : run u s.relay s.site=true
  lastOld : run u (s.finish-1) 5=(!s.last)
  last : Command (run u s.finish) (s.finish%8) s.last
  outward : ∀ a, s.send u a s.site=(a==s.first)
  comparison : ∀ a b, Command (s.path u a b) (s.finish%8) (b==s.last)
  unchanged : s.path u s.first true=run u s.finish

theorem feedback (h : Ready x) (p : s.Good x) : Feedback s (row x) := by
  obtain ⟨e,z⟩ := p
  have keepReal := e
  obtain ⟨⟨l,r,i,j⟩,g,old,src,prev,old',dst⟩ := keepReal
  have f : Command (run (row x) s.start) (s.start%8) s.first := by
    rw [round h]
    exact command (readyGo h _) l g src
  have a (v : Bool) : s.send (row x) v s.site=(v==s.first) := by
    rw [launch h e]
    have q := readyGo (g v).2.1.1 (s.relay/8-s.start/8-1)
    exact (atBit q (show s.relay%8<8 by omega) _).trans (z v true).1
  have d (v w : Bool) : Command (s.path (row x) v w) (s.finish%8) (w==s.last) := by
    rw [arrival h e (z v w)]
    exact command (readyGo (z v w).2.2.1 _) r (z v w).2.2.2.1 (z v w).2.2.2.2
  have u : s.send (row x) s.first=run (row x) s.relay := by
    rw [send,←f.value,keep,←run_add];rfl
  have w : run (row x) s.relay s.site=true := by
    rw [←u,a,beq_self_eq_true]
  have q : s.path (row x) s.first true=run (row x) s.finish := by
    rw [path,u,←w,keep,←run_add,show s.relay+(s.finish-s.relay)=s.finish by omega]
  have v := d s.first true
  rw [q,show (true==s.last)=s.last by cases s.last <;> decide] at v
  refine ⟨e.1,?_,f,(global h _ _).trans prev,w,?_,v,a,d,q⟩
  · rw [show (5:Int)=1+↑(4:Nat) by decide,global h,
      show (s.start-1)/8=s.start/8 by omega,show (s.start-1)%8=s.start%8-1 by omega]
    exact old
  rw [show (5:Int)=1+↑(4:Nat) by decide,global h,
    show (s.finish-1)/8=s.finish/8 by omega,show (s.finish-1)%8=s.finish%8-1 by omega]
  exact old'

/-- No substitution at the remote site. Flipping just the original
write flips the returned command. -/
theorem Feedback.control {u : Row} (f : Feedback s u) (a : Bool) :
    Command (s.natural u a) (s.finish%8) ((a==s.first)==s.last) := by
  have c := f.comparison a (s.send u a s.site)
  rw [path,keep,f.outward] at c
  exact c

end Trip
end Rule30.Quick.LampHop
