import Rule30.CompassQueueFlareRejoinBoard

/-! A fixed two-cell header is enough. The moving tap is
located by looking at the arriving row, where the whole upper
ray depends only on the command under inspection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open Fast (Clock Top raw)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)
open Ruler (frame)

variable (w : Word) (m : Nat)

theorem upperOrigin (j : Nat) :
    Ray.walk 0x1c4680f (2*j)>>>23=3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    have a (k : Nat) : (Ray.walk 0x1c4680f (2*j)).testBit (23+k)=(3:Nat).testBit k := by
      rw [←ih,Nat.testBit_shiftRight]
    rw [Nat.mul_succ,Nat.testBit_shiftRight,Ray.walk,Ray.hop_bit,Ray.walk,
      Ray.hop_bit,Ray.hop_bit,Ray.hop_bit]
    simp only [Nat.add_assoc,a]
    have h : Ray.walk 3 2=3 := by decide
    have f := congrArg (fun y : Nat => y.testBit i) h
    dsimp only at f
    rw [Ray.walk,Ray.hop_bit,Ray.walk,Ray.hop_bit,Ray.hop_bit,Ray.hop_bit] at f
    simpa only [Nat.add_assoc,show Ray.walk 3 0=3 from rfl] using f

theorem header : Top (board w m) (pos w m+23) 3 := by
  have h := (top w m).higher 23
  rw [upper,upperOrigin] at h
  exact h

theorem behind : start w m≤pos w m := by
  have a := enough w m
  unfold start pos pin Key.tap
  omega

def clock : Clock where
  x := board w m
  d := pos w m+23
  P := 2
  E := launch 0 w
  H := by
    intro i l
    exact (header w m).returns (P:=2) (k:=0) (by decide) i (by omega)
  B j := (pos w m+23-inspect (start w m) (2^(1+j))).toNat
  L j := by
    have h := interior (start w m) (2^(1+j))
    have a := behind w m
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show pos w m+23-↑(pos w m+23-inspect (start w m) (2^(1+j))).toNat=
        inspect (start w m) (2^(1+j)) by omega]
    exact (wall w m).changed _

theorem loaded : (clock w m).Loaded program := by
  have h : (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk 3 1).testBit (1+i.val))=raw program := by decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(header w m).run 1 (1+i.val)]
  change frame (board w m) 1 (pos w m+23+1+↑i.val)=_
  exact congrArg (frame (board w m) 1)
    (show pos w m+23+1+↑i.val=pos w m+23+↑(1+i.val:Nat) by omega)

theorem locate {q : Clock} {n j y : Nat} {a : Int} (h : Top (q.row n) a y)
    (e : Ray.walk y (q.P*2^j)=y ^^^ 1) : q.tap j=a := by
  have u := h.changed e
  have v := q.front n j
  rw [q.add] at v
  rcases Int.lt_trichotomy (q.tap j) a with z|z|z
  · exact False.elim (u.1 (v.2 _ z))
  · exact z
  exact False.elim (v.1 (u.2 _ z))

theorem moving {x : Row} {t : Nat} {i : Int} {y : Nat} (a : Int) (e : a+↑t=i)
    (h : Top (run x t) i y) : Top (frame x t) a y := by
  intro j
  rw [frame,show a+↑j+↑t=i+↑j by omega,h]

theorem tap : (clock w m).tap 10=pos w m := by
  have h : Top ((clock w m).row (count w)) (pos w m) (high (signal w)) :=
    moving (t:=ticks w) (pos w m) (by unfold pos;omega) (delivered w m)
  apply locate h
  rw [show (clock w m).P=2 from rfl]
  cases signal w <;> exact Fast.Film.verify (w:=25) (n:=12) (by decide +kernel)

theorem viewed : (clock w m).row (count w) ((clock w m).tap 10)=signal w := by
  rw [tap]
  change run (board w m) (ticks w) (pos w m+↑(ticks w))=_
  rw [pos,Int.sub_add_cancel,data]

theorem blank (i : Int) (a : pos w m+25≤i) : board w m i=false := by
  have e := header w m (i-(pos w m+23)).toNat
  rw [show pos w m+23+↑(i-(pos w m+23)).toNat=i by omega] at e
  rw [e]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3<2^2 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
