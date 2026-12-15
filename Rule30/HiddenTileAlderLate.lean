import Rule30.HiddenTileAlderQueue
import Rule30.HiddenTileBirchFeed

/-! Toggle a western operand at its use time. The entire row
then equals the corresponding ordinary installation at that
time, even when the comparison follows many previous jobs. -/
namespace Rule30.HiddenTile.Alder
open Restart (edge gap)
variable {x y : Row}

theorem samePlant (a b d : Bool) (i : Int)
    (h : ∀ k,i+↑period≤k → k<4989 → x k=y k) :
    plant a b d x i=plant a b d y i := by
  rw [plant,plant]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro m g _
    rw [mouth,mouth]
    split
    · rename_i u
      exact Birch.sameUnder _ _ _ _ u (fun k v q => h _ (by unfold period;omega) (by omega))
    rfl
  rfl

theorem sameHigh (rs es : List Job) (a b d : Bool) (i : Int)
    (l : -4850-↑(period*rs.length:Nat)≤i) :
    chain (rs++(a,b,d)::es) i=chain (rs++(a,b,!d)::es) i := by
  induction rs generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] at l
    rw [List.nil_append,List.nil_append,chain,chain,plant,plant,
      if_neg (by omega),if_neg (by omega)]
  | cons e rs ih =>
    rw [List.length_cons,Nat.mul_succ] at l
    rw [List.cons_append,List.cons_append,chain,chain]
    exact samePlant _ _ _ _ (fun k p _ => ih _ (by omega))

theorem earlier (rs es : List Job) (a b d : Bool) (t : Nat) (i : Int)
    (l : -4850-↑(period*rs.length:Nat)+↑t≤i) :
    run (board (rs++(a,b,d)::es)) t i=run (board (rs++(a,b,!d)::es)) t i := by
  apply light_cone
  intro k p _
  by_cases g : k<4989
  · rw [placed _ k (by omega),placed (rs++(a,b,!d)::es) k (by omega)]
    exact sameHigh rs es a b d _ (by omega)
  rw [border _ _ (by omega),border _ _ (by omega)]

theorem literal (rs es : List Job) (a b d : Bool) :
    Mast.flip (run (board (rs++(a,b,d)::es)) (period*rs.length+4849)) (-2)=
      run (board (rs++(a,b,!d)::es)) (period*rs.length+4849) := by
  funext i
  by_cases p : i< -1
  · have h (u : Bool) : Ready (run (board (rs++(a,b,u)::es)) (period*rs.length))
        a b u (chain es) := (placed _).after.ready
    rw [run_add,run_add]
    exact ((h d).trial.2.1.swap i p).trans ((h (!d)).trial.2.1 i p).symm
  rw [Mast.flip,if_neg (by omega)]
  exact earlier rs es a b d _ _ (by omega)

theorem subsequent (rs es : List Job) (a b d : Bool) (t : Nat)
    (l : period*rs.length+4849≤t) :
    change (board (rs++(a,b,d)::es)) (period*rs.length+4849) (-2) t=
      run (board (rs++(a,b,!d)::es)) t := by
  rw [change,if_neg (by omega),literal,←run_add,Nat.add_sub_of_le l]

end Rule30.HiddenTile.Alder
