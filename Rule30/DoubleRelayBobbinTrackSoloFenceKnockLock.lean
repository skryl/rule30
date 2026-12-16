import Rule30.DoubleRelayBobbinTrackSoloFenceKnockFilm

/-! A flash pilot reaches into the western row. Once a long enough western segment agrees, arbitrary eastern traffic cannot break the pilot before the end of that segment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Lock

variable {x y : Row} {N : Nat}

def Pilot (y : Row) := ∀t,run y t 0=flash t

theorem clear (h : Pilot y) (a : ∀d<N,x (-↑d)=y (-↑d))
    (t d : Nat) (l : t+d<N) : run x t (-↑d)=run y t (-↑d) := by
  induction t using Nat.strongRecOn generalizing d with
  | ind t ih =>
    cases t with
    | zero => exact a d (by omega)
    | succ t =>
      have w := ih t (by omega) (d+1) (by omega)
      have c := ih t (by omega) d (by omega)
      rw [run,run,Rule30.step,Rule30.step,show -(↑d:Int)-1= -↑(d+1:Nat) by omega,w,c]
      cases d with
      | succ d =>
        rw [show -(↑(d+1:Nat):Int)+1= -↑d by omega,ih t (by omega) d (by omega)]
      | zero =>
        simp only [Int.natCast_zero,Int.neg_zero,Int.zero_add]
        by_cases z : t%10=9
        · have g (i : Nat) (b : i<9) : run y (t-9+i) 0=true := by
            rw [h,flash,decide_eq_true (by omega)]
          have f (i : Nat) (b : i<9) : run x (t-9+i) 0=true := by
            have v := ih (t-9+i) (by omega) 0 (by omega)
            rw [Int.natCast_zero,Int.neg_zero] at v
            exact v.trans (g i b)
          have last (u : Row) (v : ∀i<9,run u (t-9+i) 0=true) :
              run u t 1=false := by
            have q : t-9+9=t := by omega
            have p := settled (run u (t-9)) (fun j r => by rw [←run_add,v j r])
            rwa [←run_add,q] at p
          rw [last x f,last y g]
        simp only [h t,flash,decide_eq_true z,localRule,Bool.true_or]

theorem shift (d : Nat) : strip (d+155) 0=strip d 0 := by
  unfold strip
  congr 1
  · congr 1;omega
  omega

theorem shiftMany (d p : Nat) : strip (d+155*p) 0=strip d 0 := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.mul_succ,←Nat.add_assoc,shift,ih]

theorem shape (h : Pilot y) (d : Nat) : y (-↑d)=strip d 0 :=
  texture (x:=y) (T:=d) (fun t _ => h t) d 0 (by omega)

end Lock

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
