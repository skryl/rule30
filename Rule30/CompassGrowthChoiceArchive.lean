import Rule30.CompassGrowthChoiceSeed

/-!
At most one header period from every tick, both input amounts
are once again present as literal bits. This remains true after
changing a selector write, regardless of later choices below it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame add same)
open HeadContact (Train)
open HeadSplit (header)
open Pulse (Word)

def wait (k t : Nat) := Tally.period k-t%Tally.period k
def bits (k : Nat) (z : Row) : Word := List.ofFn fun i : Fin k => z (↑i.val+1)
def retrieve (k t : Nat) (z : Row) := bits k (frame z (wait k t))

theorem periodic (data : Word) (t : Nat) :
    let k := data.length
    let p := Tally.period k
    0<wait k t ∧ wait k t≤p ∧ t+wait k t=p*(t/p+1) := by
  have a : 0<Tally.period data.length := (source data).active
  have b := Nat.mod_lt t a
  have h := Nat.mod_add_div t (Tally.period data.length)
  dsimp only [wait]
  rw [Nat.mul_succ]
  omega

theorem archive (data : Word) (t : Nat) {z : Row}
    (h : ∀ i≥(0:Int), z i=frame (source data).seed t i) :
    retrieve data.length t z=data := by
  let e := source data
  let p := Tally.period data.length
  let k := data.length
  have g (i : Int) (hi : 0≤i) : frame z (wait k t) i=e.seed i := by
    rw [same h _ _ hi,←add,(periodic data t).2.2]
    exact e.reset (t/p+1) _ hi
  apply List.ext_getElem
  · simp [retrieve,bits]
  intro i hi hj
  simp only [retrieve,bits,List.getElem_ofFn]
  rw [g _ (by omega)]
  change header data.length (Watched.pack data) (↑i+1)=_
  rw [header,if_neg (by omega),if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem retained (x y : Nat) (v : Visit) :
    let d := layout x y
    retrieve (input x y).length (time d v) (row d v)=input x y :=
  archive _ _ (fun _ _ => rfl)

theorem recurrent (x y t : Nat) :
    let k := (input x y).length
    ∃ u, 0<u ∧ u≤Tally.period k ∧ bits k (frame (code.row (input x y)) (t+u))=input x y := by
  let k := (input x y).length
  let s := time (layout x y) (initial x y)+t
  have h := periodic (input x y) s
  refine ⟨wait k s,h.1,h.2.1,?_⟩
  rw [prepare,add]
  change retrieve k s (frame (seed x y) t)=input x y
  apply archive
  intro i _
  rw [seed,row,←add]
  rfl

theorem negative (x y j : Nat) : (layout x y).tap j<0 := by
  let q := (layout x y).tape.deeper j
  have o : q.e.site=0 := rfl
  have h := q.room
  change q.e.site-↑(q.e.distance q.i)<0
  omega

/-- Indeed every ray of the header has its ordinary value for
all future times after the one-bit diagnostic. -/
theorem unaltered (x y j t : Nat) :
    let d := layout x y
    ∀ i≥(0:Int), frame (edited d j) t i=frame (examine d j true) t i := by
  let d := layout x y
  have h : d.tap (j+1)<0 := negative x y (j+1)
  apply same
  intro i hi
  exact ((restored d j).2.2 i (by omega)).trans ((separated d j).2 i (by omega))

theorem saved (x y j t : Nat) :
    let d := layout x y
    retrieve (input x y).length (time d (check d j true)+t)
      (frame (edited d j) t)=input x y := by
  apply archive
  intro i hi
  rw [unaltered x y j t i hi,examine,row,←add]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
