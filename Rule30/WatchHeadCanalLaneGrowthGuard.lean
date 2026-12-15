import Rule30.WatchHeadCanalLaneGrowthBoard

/-! Each second-letter 1 leads to a closed Canal lock. An
independent flip at the actual pass also closes the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Packet Slice

variable (n : Nat)

def veto := flip (run (board 0 n true) 6930) (root 0 n+12+6930)

private theorem zeroCone :
    Has (run (place n false true) 63810) (topAt n) 50580 zeroOutput := by
  have h := switched (Slice.common n) 127637
  rw [←changeHead,show floorAt n+↑(127637:Nat)=root 0 n+17 by unfold floorAt;omega] at h
  have q := switched h 127631
  rw [←zeroFlip,show floorAt n+↑(127631:Nat)=root 0 n+↑(pin false) by rw [floorAt,show pin false=11 from rfl];omega] at q
  have p : Has (place n false true) (floorAt n) 255240 zeroInput := by
    rw [place,if_pos rfl,base,if_neg (by decide)]
    exact q
  have g := zeroOutput_certified (fun i l => p i (by omega))
  rw [endAt] at g
  exact g

private theorem oneCone :
    Has (run (place n true true) 63810) (topAt n) 50088 oneOutput := by
  have h := switched (Slice.common n) 127632
  rw [←oneFlip,show floorAt n+↑(127632:Nat)=root 0 n+↑(pin true) by rw [floorAt,show pin true=12 from rfl];omega] at h
  have p : Has (place n true true) (floorAt n) 255240 oneInput := by
    rw [place,if_pos rfl,base,if_pos rfl]
    exact h
  have q := oneOutput_certified (fun i l => p i (by omega))
  rw [endAt] at q
  exact q

private theorem vetoCone :
    Has (run (veto n) 56880) (topAt n) 58944 vetoOutput := by
  have h := switched (receipt_certified (Slice.common n)) 127632
  rw [←vetoFlip,show floorAt n+↑(6930:Nat)+↑(127632:Nat)=root 0 n+12+6930
    by unfold floorAt;omega] at h
  have p : Has (veto n) (floorAt n+↑(6930:Nat)) 241380 vetoInput := h
  have q := vetoOutput_certified (fun i l => p i (by omega))
  rw [show floorAt n+↑(6930:Nat)+↑(56880:Nat)=floorAt n+↑(63810:Nat) by omega,endAt] at q
  exact q

private theorem checkSilence {x : Row} {t d k l z : Nat} (date : t+d=63810)
    (sameLow : ∀ i<root 0 n, x i=run (board 0 n true) t i)
    (h : Has (run x d) (topAt n) (l+11) z)
    (pos : topAt n+↑l=station 0 n-41*↑k+1)
    (eq : z%2^l=Slice.target%2^l) (ok : z >>> l∈safe (k%13)) :
    ¬Watched.alarm.eventually x := by
  have c : topAt n+63810=root 0 n := by
    unfold topAt root
    rw [show T 0=63810 from rfl]
    omega
  have far : 1<topAt n := by
    unfold topAt station site distance
    rw [show T 0=63810 from rfl]
    omega
  have back (u : Nat) (q : u≤d) (i : Int) (r : i<topAt n) :
      run x u i=run (board 0 n true) (t+u) i := by
    rw [run_add];apply light_cone
    intro j _ hi
    exact sameLow _ (by omega)
  have cover (i : Int) (r : i≤station 0 n-41*↑k) :
      run x d i=run (board 0 n true) 63810 i := by
    by_cases e : i<topAt n
    · rw [back _ (by omega) _ e,date]
    let j := (i-topAt n).toNat
    have small : j<l := by unfold j;omega
    have b := congrArg (fun y => Nat.testBit y j) eq
    dsimp only at b
    have width : j<127620 := by unfold topAt at pos;omega
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,
      Bool.true_and,h _ (by omega),Slice.aligns _ _ width,show topAt n+↑j=i by unfold j;omega] at b
    exact b
  have west (u : Nat) :
      Lower (run (board 0 n true) 63810) (station 0 n-41*↑u) u := by
    induction u with
    | zero =>
      rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
      have g := Lane.active 0 n true
      rw [show T 0=63810 from rfl] at g
      exact g
    | succ u ih =>
      rw [show station 0 n-41*↑(u+1:Nat)=station 0 n-41*↑u-41 by omega]
      exact ih.west
  have lock : Locked (run x d) (station 0 n-41*↑k) k := by
    refine ⟨?_,z >>> l,ok,?_⟩
    · intro i
      exact (cover _ (by omega)).trans (west k i)
    intro i e
    rw [Nat.testBit_shiftRight,h _ (by omega),
      show topAt n+↑(l+i:Nat)=station 0 n-41*↑k+1+↑i by omega]
  rintro ⟨u,f⟩
  by_cases e : u<d
  · rw [Watched.alarm_iff,back _ (by omega) _ (by omega),back _ (by omega) _ far] at f
    exact noPrelude 0 n true (t+u) (by rw [show T 0=63810 from rfl];omega) ((Watched.alarm_iff _).mpr f)
  rw [show u=d+(u-d) by omega,run_add] at f
  rw [show station 0 n-41*↑k=site (63823+n-k) by
    unfold station site distance at pos ⊢
    rw [show T 0=63810 from rfl] at pos ⊢
    omega] at lock
  exact absent lock.forever ⟨_,f⟩

theorem silence (a : Bool) : ¬Watched.alarm.eventually (place n a true) := by
  cases a
  · exact checkSilence n (t:=0) (k:=1879) (l:=50569) (by decide) (west n false true)
      (zeroCone n) (by unfold topAt;omega) zeroWord.1 (by rw [zeroWord.2];decide)
  exact checkSilence n (t:=0) (k:=1891) (l:=50077) (by decide) (west n true true)
    (oneCone n) (by unfold topAt;omega) oneWord.1 (by rw [oneWord.2];decide)

theorem vetoed : ¬Watched.alarm.eventually (veto n) := by
  refine checkSilence n (t:=6930) (k:=1675) (l:=58933) (by decide) ?_ (vetoCone n)
    (by unfold topAt;omega) vetoWord.1 (by rw [vetoWord.2];decide)
  intro i h
  rw [veto,flip,trial,if_neg (by omega)]

theorem positive : place n true false=board 0 n true := by
  rw [place,if_neg (by decide),base,if_pos rfl]

theorem dark (a b : Bool) (q : ¬(a=true ∧ b=false)) :
    ¬Watched.alarm.eventually (place n a b) := by
  cases b
  · cases a
    · rw [negative];exact Slice.headSilence n
    exact False.elim (q ⟨rfl,rfl⟩)
  exact silence n a

theorem first : Watched.Control.First (place n true false) (8297001+129*n) := by
  rw [positive,←show report 0 n=8297001+129*n by
    unfold report wait distance
    rw [show T 0=63810 from rfl]
    omega]
  exact (Lane.first 0 n).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
