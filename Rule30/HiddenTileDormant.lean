import Rule30.HiddenTileInstall

/-!
With the launch cell low the hidden bit stays under the idle interface.
The same lower patch disarms the seven-site detector on schedule.
-/
namespace Rule30.HiddenTile.Station
open Ruler (frame)

theorem dormant (n : Nat) (b : Bool) (t : Nat) :
    ∀ i≥port n, frame (board n false b) t i=braid (labels b) t (i-lip n) := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,board]
    by_cases a : i<lip n
    · rw [if_neg (by unfold start;omega),upper n b i hi,above,if_pos a]
    rw [braid,labels,decide_eq_false (by omega),Bool.and_false]
    split
    · rw [lane,show ((i-lip n)%26).toNat=11 by unfold start at *;omega]
      rfl
    rw [upper n b i hi,above,if_neg a,reference,if_neg (by assumption),
      lane,lane,show (i-start n)%26=(i-lip n)%26 by unfold start;omega]
  | succ t ih =>
    intro i hi
    have w := advance (braid (labels b) 0) t (i-lip n)
    rw [idle,idle] at w
    rw [advance,ih _ hi,ih _ (by omega),ih _ (by omega),
      show i+1-lip n=i-lip n+1 by omega,show i+2-lip n=i-lip n+2 by omega,w]

theorem sleeping (n : Nat) (b : Bool) : Protected (board n false b) n := by
  intro t _
  rw [Gate.Cold,dormant _ _ _ _ (by omega),dormant _ _ _ _ (by omega),
    show port n-lip n= -28 by unfold lip;omega,show port n+1-lip n= -27 by unfold lip;omega]
  cases b <;> exact ⟨rfl,rfl⟩

theorem lastGap : ∀ b, ∀ u : Fin 6, u.val≠1 →
    ¬∀ k : Fin 6, k.val≤u.val →
      braid (labels b) (15-u.val) (↑u.val-↑k.val-28)=true := by
  decide +kernel

theorem silent (n : Nat) (b : Bool) (t : Nat) : ¬Alarm (board n false b) t := by
  have c := boardLower n false b
  have z := sleeping n b
  by_cases f : moment n<t
  · exact c.after z f
  intro bad
  by_cases e : t+1=moment n
  · have g := c.ones z (-3) (by decide) (by decide)
    rw [←e,run,step,localRule,bad _ (by omega) (by omega),bad _ (by omega) (by omega),
      Bool.true_or] at g
    exact Bool.false_ne_true g
  have one (i : Int) (lo : -6≤i) (hi : i≤0) (l : port n≤i-↑t) :
      braid (labels b) t (i-↑t-lip n)=true := by
    rw [←dormant n b t _ l,frame,Int.sub_add_cancel]
    exact bad i lo hi
  by_cases a : t+6≤moment n
  · apply noGap (labels b) t (-6-↑t-lip n)
    intro k
    rw [show -6-↑t-lip n+↑k.val= -6+↑k.val-↑t-lip n by omega]
    exact one _ (by omega) (by omega) (by unfold port;omega)
  let u := moment n-t
  have l : u<6 := by unfold u;omega
  apply lastGap b ⟨u,l⟩ (by change u≠1;unfold u;omega)
  intro k hk
  change k.val≤u at hk
  have g := one (-↑k.val) (by omega) (by omega) (by unfold u port at *;omega)
  rw [show -↑k.val-↑t-lip n=↑u-↑k.val-28 by unfold lip port u;omega] at g
  change braid (labels b) (15-u) (↑u-↑k.val-28)=true
  unfold braid lane clock at *
  rw [show (15-u)%17=t%17 by unfold u moment transit at *;omega]
  exact g

theorem both (n : Nat) (a b : Bool) (t : Nat) :
    Alarm (board n a b) t ↔ t=moment n ∧ a=true ∧ b=true := by
  cases a
  · simp [silent]
  rw [powered,Station.exact (calibration n b) (upper n b)]
  simp

end Rule30.HiddenTile.Station
