import Rule30.MovingReelSandField

/-!
Normalized word codes. Equal western rows force equal bit lists up
to trailing zeros. Uniqueness also holds for requests after a carry.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding State done
open Cancel.Feedback hiding done
open Cascade (Low Ready gap layout reference pull splice)
open Spark (slots clock dates key done)

theorem gap11 (n : Nat) : clock n+11=done n := (dates _).2.symm
theorem gap132 (n : Nat) : done n+132=clock (n+1) := by
  rw [(dates _).2,(dates _).1,(dates _).1];omega

theorem gate (n : Nat) (b : Bool) (u : Word) (j : Int) :
    run (field (clock n) n (b::u)) 11 j=
    if b && decide (-40<j) then target true j else field (done n) (n+1) u j := by
  cases b
  · have e := flow (s:=clock n) (t:=done n) (n:=n+1)
      (by rw [(dates _).2];omega) (by have := gap132 n;omega) u
    rw [show done n-clock n=11 by rw [(dates _).2];omega] at e
    rw [field,slots]
    exact congrFun e j
  have e : gap 0 (clock n) (key n)=11 := by
    unfold gap finish clock;omega
  rw [field,slots,layout,←e,(pull _ _ _).1,splice,
    Cascade.reference_end (show clock n≤visit 0 (key n) from Nat.le_refl _),Spark.armed]
  by_cases h : -40<j
  · rw [if_neg (by omega),if_pos (by simp [h])]
  rw [if_pos (by omega),if_neg (by simp [h])];rfl

theorem normalize (n m : Nat) (u : Word) :
    field (clock n) n u=field (clock m) m u := by
  induction u generalizing n m with
  | nil =>
    funext j
    rw [field,field,slots,slots,layout,layout,steady,steady m]
  | cons b u ih =>
    apply back (r:=5) (k:=11)
    · intro j l
      rw [field,field,Spark.ahead _ (by omega),Spark.ahead _ (by omega),steady,steady m]
    funext j
    rw [gate,gate,periodicGap (gap132 n) (gap132 m) (ih _ _)]

theorem above (u : Word) {j : Int} (l : 5<j) :
    code u j=run ether (clock 0) j := by
  rw [code,field,Spark.ahead u (by omega)]

theorem firstBit (b : Bool) (u : Word) : code (b::u) 5=b := by
  have e := flow (s:=0) (n:=0) (t:=clock 0) (Nat.zero_le _) (Nat.le_refl _) (b::u)
  rw [Nat.sub_zero] at e
  rw [code,←e]
  exact (Spark.start (b::u)).pins.2

theorem dropped {b : Bool} {u v : Word} (h : code (b::u)=code (b::v)) : code u=code v := by
  have f : field (done 0) 1 u=field (done 0) 1 v := by
    funext j
    by_cases w : -40<j
    · rw [field,field,Cascade.clear_seam (Spark.spaced (Spark.more 0) u) w,
        Cascade.clear_seam (Spark.spaced (Spark.more 0) v) w]
    have g := congrFun (congrArg (fun z => run z 11) h) j
    dsimp only [code] at g
    simpa only [gate,w,decide_false,Bool.and_false,Bool.false_eq_true,if_false] using g
  have g := flow (s:=done 0) (n:=1) (t:=clock 1)
    (by decide) (Nat.le_refl _)
  rw [code,code,normalize 0 1,normalize 0 1,←g,←g,f]

theorem injective {u v : Word} (l : u.length=v.length) (h : code u=code v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at l
    | cons c v =>
      have f : b=c := by rw [←firstBit b u,h,firstBit]
      subst c
      rw [ih (by simpa using l) (dropped h)]

end Rule30.MovingReel.Sand
