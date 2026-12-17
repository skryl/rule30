import Rule30.TrackGraftCut

/-! Compare the natural orbit to a cut at any one of the high
X and Y contacts in the last surviving lane. Every remaining
contact in that lane goes low, and the entire future of the
edited row is free of the stationary alarm. -/
namespace Rule30.TrackGraft
open TrackBrake (clock view digit)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {x y : Row} {d j m : Nat}

theorem left_of_edit (x : Row) (z i : Int) (t : Nat) (l : i+↑t<z) :
    run (flip x z) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,flip,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Portal.persists (h : Portal x d true) (l : clock (j+m)≤leadTime d) :
    ∃u : Nat,Broken u ∧ ∀i : Int,0≤i → i≤69 →
      run (interrupt x d j) (84*m) (↑(endTime d)+i-↑(clock (j+m)))=digit u i := by
  obtain ⟨u,a,b⟩ := (failed j).after m
  refine ⟨u,a,?_⟩
  intro i r e
  have t : clock (j+m)=clock j+84*m := by unfold clock;omega
  rw [t] at l
  have q := TrackBrake.cone (a:=↑(endTime d)-↑(clock j)) (t:=84*m) (j:=i)
    (x:=interrupt x d j) (y:=digit (notch j))
    (by intro n o p;apply h.damage (by omega) n (by omega) (by omega))
  rw [b i (by omega),view,show ↑(endTime d)-↑(clock j)+i-↑(84*m:Nat)=
    ↑(endTime d)+i-↑(clock (j+m)) by omega] at q
  exact q

theorem Portal.remaining (h : Portal x d true) (l : clock (j+m)≤leadTime d) :
    run x (clock (j+m)) (pin d (j+m))=true ∧
    run (interrupt x d j) (84*m) (pin d (j+m))=false := by
  obtain ⟨u,a,b⟩ := h.persists l
  refine ⟨h.high l,?_⟩
  rw [pin,b 3 (by decide) (by decide)]
  exact a.effects.1

theorem collisions (u : Nat) (j : Int) :
    digit (collision u) j=(digit u (j-16) || decide (j=0)) := by
  rw [show digit u (j-16)=_ from (TrackBrake.shifted u 16 j).symm]
  by_cases a : 0≤j
  · rw [digit,digit,collision,if_pos a,if_pos a,Nat.testBit_or,
      show (1:Nat).testBit j.toNat=decide (0=j.toNat) by exact Nat.testBit_two_pow (n:=0)]
    simp [show 0=j.toNat ↔ j=0 by omega,show j.toNat=0 ↔ j=0 by omega]
  rw [digit,digit,if_neg a,if_neg a,decide_eq_false (by omega),Bool.or_false]

theorem obsolete {u : Nat} (b : Broken u) (left : ∀i : Int,i<84 → y i=scene true i)
    (right : ∀i : Int,0≤i → i≤69 → y (84+i)=digit u i) (s : Nat) :
    ¬alarm.fires (run y s) := by
  intro g
  have q : RightMemory.Ready y (-130) false := by
    apply RightMemory.start
    · intro n
      rw [left _ (by omega),scene,if_pos (by omega),RightMemory.seed,if_pos (by omega)]
      congr 1;omega
    intro i l r
    rw [left _ (by omega),scene,if_pos (by omega),RightMemory.seed,if_neg (by omega),
      show (-130:Int)+i+130=i by omega]
  by_cases late : 84<s
  · exact retired q s late (ordered_guard g)
  have c (j : Int) (a : -168≤j) (p : j≤85) : y (68+j)=digit (collision u) j := by
    rw [collisions]
    by_cases l : j<16
    · rw [left _ (by omega),scene,if_neg (by omega),if_pos (by omega),digit,if_neg (by omega),
        Bool.false_or]
      simp only [show 68+j=68 ↔ j=0 by omega]
    rw [show 68+j=84+(j-16) by omega,right _ (by omega) (by omega),decide_eq_false (by omega),
      Bool.or_false]
  by_cases e : s=84
  · subst s
    have a := (ends_of_alarm g).2
    rw [(terminal_response _ c).2,b.effects.2] at a
    contradiction
  have z := TrackBrake.cone (a:=0) (t:=s) (j:=-16+↑s) (x:=y) (y:=scene true)
    (by intro i l r;rw [Int.zero_add,left i (by omega)])
  rw [Int.zero_add,view,view,show (-16:Int)+↑s-↑s=-16 by omega,
      (ends_of_alarm g).1,(show Stage (scene true) true from fun _ _ => rfl).early s (by omega)] at z
  contradiction

theorem Portal.no_report (h : Portal x d true) (l : clock j≤leadTime d) (s : Nat) :
    ¬alarm.fires (run (interrupt x d j) s) := by
  have e := spacing d
  by_cases r : clock j+s<leadTime d
  · intro f
    have a := (ends_of_alarm f).2
    rw [interrupt,left_of_edit _ _ _ _ (by unfold pin;omega),←run_add,h.pre _ r] at a
    contradiction
  let m := 2*d+3-j
  have t : clock (j+m)=leadTime d := by
    unfold leadTime TrackBrake.release clock at l ⊢
    unfold m;omega
  have p : clock j+84*m=leadTime d := by rw [←t];unfold clock;omega
  obtain ⟨u,b,a⟩ := h.persists (Nat.le_of_eq t)
  have v : 84*m≤s := by omega
  rw [show s=84*m+(s-84*m) by omega,run_add]
  apply obsolete b
  · intro i z
    rw [interrupt,left_of_edit _ _ _ _ (by unfold pin;omega),←run_add,p,h.staged _ (by omega)]
  intro i z f
  rw [show (84:Int)+i=↑(endTime d)+i-↑(clock (j+m)) by omega,a i z f]

end Rule30.TrackGraft
