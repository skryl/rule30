import Rule30.CompassQueueFlareFocusCode

/-! Construct a suitable origin for every cyclic table using
a framed raw header, including the all-empty table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock raw)
open CTS (Program)
open Ruler (frame)
open Pulse (Word)

def train (u : Word) := HeadSplit.bare u.length (Watched.pack u)

private theorem moving (e : HeadContact.Train) (t : Nat) (p : 0<t) :
    frame (frame e.seed 1) t (e.site-↑(2*(1+t):Nat))≠
      frame e.seed 1 (e.site-↑(2*(1+t):Nat)) := by
  have a := (e.start.after (1+t)).1
  have b := (e.start.after 1).2 (e.site-↑(2*(1+t):Nat)+↑(1:Nat)) (by omega)
  rw [←Ruler.add,frame,frame,
    show e.site-↑(2*(1+t):Nat)+↑(1+t:Nat)=e.site-↑(1+t:Nat) by omega,a,b]
  decide

def rawOrigin (u : Word) : Clock where
  x := frame (train u).seed 1
  d := 0
  P := (train u).period
  E := 0
  H := by
    intro i hi
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact Ruler.same (train u).ready 1 _ hi
  B j := 2*(1+(train u).period*2^j)
  L j := moving (train u) _ ((train u).positive j)

def orderOf (u : Word) := (u.length+2-3)+1

theorem power (u : Word) : (rawOrigin u).P=2^orderOf u := by
  change 2*2^(u.length+2-3)=_
  rw [orderOf,Nat.pow_succ']

theorem room (u : Word) : origin (rawOrigin u) (↑u.length+2) := by
  have z : ∀ i : Int,(u.length:Int)+1<i → (train u).seed i=false := HeadSplit.above _ _
  exact ⟨show (0:Int)≤↑u.length+2 by omega,fun i hi => (Pulse.dark z 1).2 _ (by omega)⟩

theorem read (u : Word) : (rawOrigin u).table u.length (rawOrigin u).x=u := by
  have p := (train u).active
  apply List.ext_getElem
  · simp [Clock.table]
  intro i hi hj
  simp only [Clock.table,List.getElem_ofFn]
  change frame (frame (train u).seed 1) ((train u).period-1) (0+1+↑i)=_
  rw [←Ruler.add,Nat.add_sub_of_le p,(train u).ready _ (by change (0:Int)≤_;omega)]
  change HeadSplit.header u.length (Watched.pack u) (0+1+↑i)=_
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),show (0+1+↑i-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem literal (p : Program) : (rawOrigin (raw p)).Loaded p := read _

theorem calibrated (p : Program) : (rawOrigin (data p)).Enabled p := read _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
