import Rule30.CompassBellCrestTempoFieldTapPath

/-! At the launch, ordinary rows for opposite promoted bits differ
at one cell. Changing phase permission instead changes one separate
cell and preserves the entire upper Queue history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (Clock)
open Pulse (Word)
open Plan (Target)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

variable (c : Clock) (n j : Nat) (e : Bool)

theorem changePhase :
    let t := c.P*n
    let r := Key.tap (station t)+2+↑(Tap.phaseSite (Key.polarity c j))
    flip (run (board c n j e) t) r=run (board c n j (!e)) t := by
  let t := c.P*n
  let a := Key.tap (station t)+2
  let p := Key.polarity c j
  let r := a+↑(Tap.phaseSite p)
  have l : Tap.phaseSite p<11 := by cases p <;> decide
  have u := (launchAt c n j e).phase
  have v := launchAt c n j (!e)
  dsimp only
  funext i
  by_cases lo : i<a
  · exact (u.1 i (by unfold Tap.place;change i<Key.tap (station t)-1+↑(3:Nat);unfold a at lo;omega)).trans
      (v.1 _ (by unfold Tap.place;change i<Key.tap (station t)-1+↑(3:Nat);unfold a at lo;omega)).symm
  by_cases hi : i<a+11
  · have g := (u.2 (i-a).toNat (by omega)).trans (v.2 _ (by omega)).symm
    rwa [show Key.tap (station (c.P*n))+2+↑(i-a).toNat=i by unfold a t at *;omega] at g
  rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (show i≠r by unfold r;omega),
    retained _ _ _ _ _ _ (by unfold pos input;unfold a t at *;omega),
    retained _ _ _ _ _ _ (by unfold pos input;unfold a t at *;omega)]

theorem changeHead (q : Clock) (u : Nat) :
    let a := Focus.age q u
    let b := Focus.age q (u+2^(j+1))
    let t := q.P*n
    flip (run (board a n j e) t) (input t)=run (board b n j e) t := by
  let a := Focus.age q u
  let b := Focus.age q (u+2^(j+1))
  let t := q.P*n
  have atTap (w : Nat) (i : Int) (l : input t≤i) :
      run (board (Focus.age q w) n j e) t i=q.row (w+n) (q.tap (j+1)+(i-input t)) := by
    rw [retained _ _ _ _ _ _ (by change pos q n+↑t≤i;unfold pos;unfold t at *;omega),
      ←Focus.aged,Clock.row,Ruler.frame,shift,Focus.location]
    change run (q.row w) t _=run (q.row w) t _
    rw [show i+(q.tap (j+1)-pos (Focus.age q w) n)=q.tap (j+1)+(i-input t)+↑t by
      change i+(q.tap (j+1)-pos q n)=_
      unfold pos t;omega]
    rfl
  dsimp only
  funext i
  rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip]
  by_cases g : i<input t
  · rw [if_neg (show i≠input t by omega),board,board]
    change run _ (a.P*n) i=run _ (b.P*n) i
    rw [(reaches ..).1,(reaches ..).1,destination,destination,Focus.polarity,Focus.polarity]
    rw [show (Focus.age q u).P*n=t by rfl,show (Focus.age q (u+2^(j+1))).P*n=t by rfl]
    change i<Key.tap (station t)+13 at g
    split
    · rfl
    rfl
  rw [atTap _ _ (by omega),atTap _ _ (by omega),show u+2^(j+1)+n=u+n+2^(j+1) by omega]
  have v := q.front (u+n) (j+1)
  split
  · rename_i h
    rw [h,Int.sub_self,Int.add_zero]
    exact (Bool.eq_not_of_ne v.1).symm
  rw [v.2 _ (by unfold t at *;omega)]

theorem swap (p : Target) (u v : Word) (f : Word → Nat) (l : ∀ b,f (u++b::v)=u.length) :
    let t := Focus.tick (Focus.Any.seed p) p.prog u (v.length+1)
    flip (run ((install p f).row (u++false::v)) t) (input t)=
      run ((install p f).row (u++true::v)) t := by
  have g (b : Bool) : schedule p f (u++b::v)=
      (u.length,Focus.duration p.prog u (v.length+1)) := by
    rw [schedule,l,List.take_left,List.drop_left,List.length_cons]
  dsimp only [install]
  rw [installed _ _ _ _ _ (g false),installed _ _ _ _ _ (g true),boardAt,boardAt,source,source,Focus.offset]
  exact changeHead (Focus.duration p.prog u (v.length+1)) (Focus.address u)
    (permit p (3*u.length)) (Focus.Any.seed p) (launch 0 (u++false::v))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
