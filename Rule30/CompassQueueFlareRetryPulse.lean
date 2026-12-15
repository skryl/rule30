import Rule30.CompassQueueFlareRetry

/-! A mark can be tested partway through an ordinary wait.
Carry the actual upper word through the rest of that wait,
including the one-cell diagnostic and its entire aftermath. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
open Fast (Top)
open Center.Reverse (word)

def depart (i e z : Nat) : Nat → Nat
  | 0 => walk z i ^^^ 2^e
  | j+1 => Watched.tick (edge (i+j)) (depart i e z j)

def testFlip (i r e k z : Nat) :=
  (cycle z%16==8) && waits due k (depart i e z r)

variable {x : Row} {n y z m i r e k : Nat}

theorem stable (t : Nat) (a : Int) (g : a+↑t<site n+↑e) :
    run (Copy.flip (run x i) (site n+↑e)) t a=run x (i+t) a := by
  rw [run_add]
  apply light_cone
  intro j _ l
  rw [Copy.flip,if_neg (by omega)]

theorem track (a : Armed x (site n)) (h : Top x (site n) z)
    (t : Nat) (l : i+t≤11) (s : t≤e) :
    Top (run (Copy.flip (run x i) (site n+↑e)) t) (site n) (depart i e z t) := by
  induction t with
  | zero =>
    have y := path a h (show i≤11 by omega)
    intro j
    rw [run,Copy.flip,y j,depart,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rename_i q
      rw [decide_eq_true (by omega),Bool.xor_true]
    rename_i q
    rw [decide_eq_false (by omega),Bool.xor_false]
  | succ t ih =>
    rw [run,depart]
    apply step _ (ih (by omega) (by omega))
    intro j hj
    rw [stable _ _ (by omega)]
    exact (a.prefix (i+t) (by omega)).1 j hj

theorem rearmFlip (a : Armed x (site n)) (h : Top x (site n) z)
    (p : cycle z%16=8) (t : i+r=11) (l : r+4≤e) :
    Armed (run (Copy.flip (run x i) (site n+↑e)) r) (site n) := by
  have g := a.rearmed ((reading a h).trans p)
  rw [←t] at g
  constructor
  · intro j hj
    rw [stable _ _ (by omega)]
    exact g.1 j hj
  rw [←g.2]
  have eq (j : Nat) (b : Int) (u : b+↑j+↑r≤site n+↑e) :
      word (run (Copy.flip (run x i) (site n+↑e)) r) b j=
        word (run x (i+r)) b j := by
    induction j generalizing b with
    | zero => rw [word,word]
    | succ j ih =>
      rw [word,word,stable _ _ (by omega),ih _ (by omega)]
  exact eq _ _ (by omega)

theorem afterFlip (a : Armed x (site n)) (h : Top x (site n) y)
    (p : waits (testFlip i r e k) m y=true) (t : i+r=11) (l : r+4≤e) :
    first (Copy.flip (run x (11*m+i)) (site n+↑e)) (r+(11*k+11+flightTime n)) := by
  obtain ⟨z,q,b,c,_⟩ := through a h p
  rw [testFlip,Bool.and_eq_true,beq_iff_eq] at q
  rw [run_add]
  apply first.shift (alarm (rearmFlip b c q.1 t l)
    (track b c r (by omega) (by omega)) q.2)
  intro j u
  have w := (b.prefix (i+j) (by omega)).1.quiet (by unfold site;omega) (by unfold site;omega)
  unfold lit
  rw [stable _ _ (by unfold site;omega),stable _ _ (by unfold site;omega),
    stable _ _ (by unfold site;omega),stable _ _ (by unfold site;omega)]
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
