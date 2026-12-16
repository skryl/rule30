import Rule30.TrackChimeSieveRank

/-! On the unchanged headered orbit the first zero immediately
past the literal data can be the reference column. There is no
input-dependent trigger frequency. A flag begins on every tick. -/
namespace Rule30.TrackChime.Sieve
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

def rim := 8+((TrackOrigin.literal p).data w).length
def shift (j : Nat) := rim p w+2^j+Short.reach (2^j%143)

theorem blank (i : Int) (e : (rim p w:Int)≤i) : Cone.row p w i=false := by
  unfold rim at e
  rw [Cone.row,Short.data _ _ (by omega),Penta.Observer.row,Encoding.row]
  have a : (TrackOrigin.literal p).start w=0 := rfl
  rw [a,if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  simp [TrackOrigin.literal,Watched.code,Period.read]

theorem top (i : Int) (e : (rim p w:Int)≤i) :
    Ruler.frame (Cone.row p w) 1 i=Cone.row p w i := by
  rw [Ruler.frame,run,run,Rule30.step,blank p w _ (by omega),blank p w _ (by omega),
    blank p w _ (by omega),blank p w _ e]
  rfl

theorem bottom (j : Nat) :
    Ruler.frame (Cone.row p w) (1*2^j) (↑(rim p w)-↑(shift p w j))≠
      Cone.row p w (↑(rim p w)-↑(shift p w j)) := by
  have f (n : Nat) : 2^n%143≠0 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have z := Short.bounds _ (f j)
  have y : ↑(rim p w)-↑(shift p w j)=(8:Int)-↑(8+2^j+Short.reach (2^j%143):Nat) := by
    unfold shift
    omega
  rw [Nat.one_mul,y]
  exact Short.shifted _ _ _ z.1 z.2.2

def field : Clock where
  x := Cone.row p w
  d := ↑(rim p w)
  P := 1
  E := 0
  B := shift p w
  H := top p w
  L := bottom p w

theorem unit : (field p w).P=1 := rfl

def base (i : Nat) := rim p w+7+3*i

theorem scale (i : Nat) : Cone.half p w i=2^base p w i := by
  have e : 0<(Rotor.Front.Pair.Compass.Queue.data p).length := by
    rw [Rotor.Front.Pair.Compass.Queue.length]
    exact Nat.mul_pos (Nat.succ_pos _) p.positive
  rw [Cone.half,Cone.period,TrackOrigin.scale]
  change 2^(w.length+1)*(2*2^((Rotor.Front.Pair.Compass.Queue.data p).length+2-3)*2^4)*
    2^Cone.rank i=2^base p w i
  rw [←Nat.pow_succ',←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  apply congrArg (Nat.pow 2)
  simp only [base,rim,(TrackOrigin.compact p w).2.2,Cone.rank,List.length_append,
    List.length_cons,List.length_nil]
  omega

end Rule30.TrackChime.Sieve
