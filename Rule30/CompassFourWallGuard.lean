import Rule30.CompassFourWallRead

/-!
On the canonical zero run a fixed seven-cell window can show only
eight words. In each word the first bit follows a Boolean function
of four of the other bits. A change of just the first bit therefore
violates the test at once, regardless of temporal phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
open Plan.Packed (pack pack_bit)

def codes := [36,62,2,70,106,43,40,45]
def stamp (z : Row) := pack (fun i => z i) 7
def valid (z : Row) := stamp z ∈ codes
def alarm (z : Row) := ¬valid z

theorem stamp.bit (z : Row) (i : Nat) (h : i<7) :
    (stamp z).testBit i=z i := by
  rw [stamp,pack_bit,decide_eq_true h,Bool.true_and]

private def word (w : Nat) : Nat → Nat
  | 0 => w <<< 1
  | t+1 => Watched.tick (Watched.clock t) (word w t)

private theorem truncate (w t : Nat) :
    Watched.Match (word w t) (word (w%2^12) t) (13-t) := by
  induction t with
  | zero =>
    intro j hj
    rw [word,word]
    cases j with
    | zero => simp [Nat.testBit_shiftLeft]
    | succ i => simp [Nat.testBit_shiftLeft,Watched.initial w 12 i (by omega)]
  | succ t ih =>
    intro j hj
    rw [word,word]
    have e : 13-t=(13-(t+1))+1 := by omega
    rw [e] at ih
    exact ih.tick _ _ hj

private theorem table : ∀ w∈Watched.zone, ∀ t : Fin 4,
    word w t.val%2^7∈codes := by decide +kernel

private theorem checked {w t : Nat} (h : Watched.Locked w) (ht : t<4) :
    word w t%2^7∈codes := by
  have same : Watched.Match (word w t) (word (w%2^12) t) 7 :=
    fun j hj => truncate w t _ (by omega)
  rw [same.clip]
  exact table _ h ⟨t,ht⟩

private theorem early (w t : Nat) (ht : t<4) :
    run (Watched.row w) t=Watched.state t (word w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),word]
    apply Watched.one
    intro u
    rw [show t=0 by omega,word]
    simp [Nat.testBit_shiftLeft]

/-- The check is continuously enabled, including the initial row. -/
theorem silent (t : Nat) : valid (run base t) := by
  have e : stamp (run base t)=word (Watched.word payload (t/4)) (t%4)%2^7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [stamp,pack_bit,Nat.testBit_mod_two_pow]
    by_cases h : i<7
    · rw [shifted,show t=4*(t/4)+t%4 by omega,run_add,Watched.orbit (locked.live _),
        early _ _ (by omega),show (i:Int)+1=1+↑i by omega,Watched.right,
        show (4*(t/4)+t%4)/4=t/4 by omega,show (4*(t/4)+t%4)%4=t%4 by omega]
    simp [h]
  rw [valid,e]
  exact checked (locked.forever _) (by omega)

def predict (z : Row) := (z 1 ^^ z 2) && z 3 && !z 6

theorem valid.predict {z : Row} (h : valid z) : z 0=Wall.predict z := by
  have e : ∀ w∈codes, w.testBit 0=((w.testBit 1 ^^ w.testBit 2) &&
      w.testBit 3 && !w.testBit 6) := by decide +kernel
  have q := e _ h
  rw [stamp.bit _ _ (by decide),stamp.bit _ _ (by decide),stamp.bit _ _ (by decide),
    stamp.bit _ _ (by decide),stamp.bit _ _ (by decide)] at q
  exact q

theorem valid.start {z : Row} {s : State} (h : valid z) (r : Ready z key s) :
    s=Counter.start := by
  have e : ∀ w∈codes, w.testBit 2=true → w.testBit 3=false → w.testBit 6=false → w=36 :=
    by decide +kernel
  have a : (stamp z).testBit 2=true := by rw [stamp.bit _ _ (by decide)];exact r 2
  have b : (stamp z).testBit 3=false := by rw [stamp.bit _ _ (by decide)];exact r 3
  have c : (stamp z).testBit 6=false := by
    rw [stamp.bit _ _ (by decide),r 6]
    exact (show tail key 0=false by decide +kernel)
  have q := e _ h a b c
  have bits (i : Nat) (hi : i<7) : z ↑i=(36:Nat).testBit i := by
    rw [← q,stamp.bit _ _ hi]
  rw [← r.bits,read]
  have d : z 5=true := bits 5 (by decide)
  have b : z 4=false := bits 4 (by decide)
  have a : z 1=false := bits 1 (by decide)
  have c : z 0=false := bits 0 (by decide)
  rw [d,b,a,c]
  rfl

theorem crossing {x y : Row} (h : Rightmost x y 0) (g : valid y) : alarm x := by
  intro e
  apply h.1
  rw [e.predict,g.predict,predict,predict,h.2 1 (by decide),h.2 2 (by decide),
    h.2 3 (by decide),h.2 6 (by decide)]

theorem before {x y : Row} {j : Int} (h : Rightmost x y j) (lt : j<0) (g : valid y) :
    valid x := by
  have e : stamp x=stamp y := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [stamp,stamp,pack_bit,pack_bit,h.2 i (by omega)]
  rw [valid,e]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
