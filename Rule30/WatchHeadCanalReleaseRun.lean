import Rule30.WatchHeadCanalRelease

/-! Composition of arbitrary upper edits with the same western
preparation. A report or a lock certifies every tick including the
unobserved approach to the comparison row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Release
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

variable (r : Release) (n : Nat)

def Segment (t : Nat) (x : Row) (z : Nat) : Prop :=
  (∀ i<r.root n-↑t, x i=run (r.setup n) t i) ∧ Top x (r.start n+↑t) z

def atStation (k : Nat) := site (r.distance+n-k)
def left (k : Nat) := r.span-41*k

def Recognized (z k d : Nat) (test : Nat → Nat → Bool) :=
  z%2^(r.left k)=r.target%2^(r.left k) ∧ inspect test d (r.phase+k) (z >>> r.left k)=true

instance (z k d : Nat) (test : Nat → Nat → Bool) : Decidable (r.Recognized z k d test) := by
  unfold Recognized
  infer_instance

theorem beginRun (a : Nat) : r.Segment n 0 (r.place n a) (r.whole a) := by
  simpa only [Segment,Int.natCast_zero,Int.sub_zero,Int.add_zero,run] using
    And.intro (r.western n a) (r.allBits n a)

theorem positions (k : Nat) (h : r.phase+k≤21) :
    r.atStation n k=r.station n-41*↑k ∧ r.endAt n+↑(r.left k)=r.atStation n k+1 := by
  have := r.long
  unfold endAt atStation station distance site left
  omega

theorem intact {k : Nat} (w : r.phase+k≤21) :
    Lower (run (r.setup n) r.T) (r.atStation n k) (r.phase+k) := by
  rw [(r.positions n k w).1]
  exact Fork.westward (r.active n) k

variable {r n} {x : Row} {z k d t : Nat}

theorem Segment.after (h : r.Segment n t x z) (u : Nat) :
    r.Segment n (t+u) (run x u) (Ray.walk z u) := by
  constructor
  · intro i l
    rw [run_add]
    apply light_cone
    intro m _ p
    exact h.1 m (by omega)
  rw [show r.start n+↑(t+u:Nat)=r.start n+↑t+↑u by omega]
  exact Fork.advance h.2 u

theorem Segment.changed (h : r.Segment n t x z) (j : Nat) :
    r.Segment n t (flip x (r.root n+↑j+↑t)) (z ^^^ 2^(2*r.T+j)) := by
  constructor
  · intro i l
    rw [flip,trial,if_neg (by omega),h.1 _ l]
  have p := Fork.switch h.2 (2*r.T+j)
  rw [show r.start n+↑t+↑(2*r.T+j:Nat)=r.root n+↑j+↑t by unfold root;omega] at p
  exact p

theorem Segment.cut (h : r.Segment n r.T x z) (w : r.phase+k≤21)
    (e : z%2^(r.left k)=r.target%2^(r.left k)) :
    x=lay (r.atStation n k) (r.phase+k) (z >>> r.left k) := by
  have p := (r.positions n k w).2
  have a := h.2
  rw [r.date] at a
  funext i
  by_cases l : i≤r.atStation n k
  · have o : run (r.setup n) r.T i=lay (r.atStation n k) (r.phase+k) (z >>> r.left k) i := by
      rw [show i=r.atStation n k-↑(r.atStation n k-i).toNat by omega,r.intact _ w,lower]
    by_cases u : i<r.endAt n
    · exact (h.1 i (by unfold root start;omega)).trans o
    let j := (i-r.endAt n).toNat
    have small : j<r.left k := by unfold j;omega
    have eq := congrArg (fun m => Nat.testBit m j) e
    dsimp only at eq
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true small,
      Bool.true_and,Bool.true_and,←a,r.aligned n j (by unfold left at small;unfold width;omega),
      show r.endAt n+↑j=i by unfold j;omega] at eq
    exact eq.trans o
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=r.atStation n k+1+↑j :=
    ⟨(i-r.atStation n k-1).toNat,by omega⟩
  rw [upper,←p,a.higher]

private theorem prelude (w : r.phase+k≤21) (l : t≤r.T)
    (p : run x t=lay (r.atStation n k) (r.phase+k) z) (u : Nat) (g : u≤t) :
    ¬Watched.alarm.fires (run x u) := by
  have q : Lower (run x t) (r.atStation n k) (r.phase+k) := by rw [p];exact lower _ _ _
  have h := Fork.westward q (21-(r.phase+k))
  rw [show r.atStation n k-41*↑(21-(r.phase+k):Nat)=Latch.origin t (r.T+n-t) by
    unfold atStation distance Latch.origin Latch.distance site;omega,
    show r.phase+k+(21-(r.phase+k))=21 by omega] at h
  exact Latch.before (h.phase (by decide)) u g

theorem Segment.report (h : r.Segment n r.T (run x t) z) (w : r.phase+k≤21) (l : t≤r.T)
    (q : r.Recognized z k d sends) :
    Watched.Control.First x (t+(d+129*(r.distance+n-k))) := by
  have p := h.cut w q.1
  obtain ⟨v,s⟩ := signal q.2 (r.atStation n k)
  obtain ⟨f,b⟩ := fires (deliver v s (r.distance+n-k)).1
  refine ⟨by rw [run_add,p];exact f,?_⟩
  intro i e
  by_cases u : i≤t
  · exact prelude w l p _ u
  rw [show i=t+(i-t) by omega,run_add,p]
  exact b _ (by omega)

theorem Segment.reject (h : r.Segment n r.T (run x t) z) (w : r.phase+k≤21) (l : t≤r.T)
    (q : r.Recognized z k d sleeps) : ¬Watched.alarm.eventually x := by
  have p := h.cut w q.1
  rintro ⟨i,f⟩
  by_cases u : i≤t
  · exact prelude w l p _ u f
  rw [show i=t+(i-t) by omega,run_add,p] at f
  exact absent (silent q.2 (r.atStation n k)) ⟨_,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Release
