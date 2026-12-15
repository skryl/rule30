import Rule30.CyclicScanHeads

/-! Exact separation of a pending record from all other material.
At every eligible edit time the entire row outside its interval is
unchanged, including the inverse timing stripe. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def position (u v : Input) := east (u++v).length u.length

theorem room (u v : Input) :
    port (u++v).length+1484≤position u v := by
  unfold port deadline position east
  simp only [List.length_append]
  omega

theorem headImage (u v : Input) (j : Int) (l : position u v≤j) :
    board (u++v) j=
      if j<launch (u++v).length then
        (Balance.image 0 (path (front (u++v).length u))).testBit (j-position u v).toNat
      else if j<launch (u++v).length+234 then
        (HiddenTile.initial false).testBit (j-launch (u++v).length).toNat
      else lane false 0 (j-launch (u++v).length) := by
  have a := room u v
  rw [board,if_neg (by omega)]
  split
  next h =>
    have m := (installed (u++v)).1
    rw [divide] at m
    have z := Balance.strip m
    have g := pathSize (u++v).length u
    rw [show launch (u++v).length-↑(width (path (front (u++v).length u)))=position u v by
      unfold launch position east;omega] at z
    have f := z (j-position u v).toNat (by unfold launch position east at *;omega)
    rw [show position u v+↑(j-position u v).toNat=j by omega] at f
    exact f
  rename_i h
  dsimp [raw];rw [if_neg h]

theorem upperSame (u v : Input) (r s : Pair) (t : Nat) (j : Int)
    (l : position u (r::v)≤j) :
    frame (board (u++r::v)) t j=frame (board (u++s::v)) t j := by
  apply Ruler.same (a:=position u (r::v)) _ t j l
  intro k g
  have a : position u (s::v)=position u (r::v) := by simp [position]
  rw [headImage _ _ _ g,headImage u (s::v) k (by rw [a];exact g),a]
  simp

theorem tailSize (u v : Input) :
    position u v-↑(width (stock v))=port (u++v).length-76 := by
  unfold stock position east port deadline
  rw [width_append,width_append,Pace.length,(storage v).1,(Balance.plain _).1,
    show width Balance.tail=234 by decide,List.length_append]
  omega

theorem tailImage (u v : Input) (t : Nat) (l : t<entry (u++v).length u)
    (j : Int) (a : port (u++v).length≤j) (b : j<position u v) :
    frame (board (u++v)) t j=(Balance.image t (stock v)).testBit
      (j-(port (u++v).length-76)).toNat := by
  have q : Cold (frame (raw (u++v)) t) (position u v) t (stock v++[]) := by
    rw [List.append_nil];exact waiting u v t l
  have e := Balance.strip q
  have m := tailSize u v
  rw [m] at e
  have d := e (j-(port (u++v).length-76)).toNat (by omega)
  rw [show port (u++v).length-76+↑(j-(port (u++v).length-76)).toNat=j by omega] at d
  rw [upper _ _ _ a,d]

theorem belowSame (u z v : Input) (e : u.length=z.length) (t : Nat)
    (l : t<entry (u++v).length u) (k : t<entry (z++v).length z) :
    ∀ j<position u v, frame (board (u++v)) t j=frame (board (z++v)) t j := by
  have n : (u++v).length=(z++v).length := by simp [e]
  have p : position u v=position z v := by unfold position;rw [n,e]
  have a := room u v
  have same (t : Nat) (b : t<entry (u++v).length u) (f : t<entry (z++v).length z)
      (j : Int) (r : port (u++v).length≤j) (g : j<position u v) :
      frame (board (u++v)) t j=frame (board (z++v)) t j := by
    rw [tailImage _ _ _ b _ r g,tailImage _ _ _ f _ (by rw [←n];exact r) (by omega),n]
  induction t with
  | zero =>
    intro j g
    by_cases r : port (u++v).length≤j
    · exact same _ l k j r g
    rw [n] at r
    rw [Ruler.origin,Ruler.origin,board,board,n,if_pos (by omega),if_pos (by omega)]
  | succ t ih =>
    intro j g
    by_cases r : port (u++v).length≤j
    · exact same _ l k j r g
    have q := ih (by omega) (by omega)
    rw [HiddenTile.advance,HiddenTile.advance,q _ g,q (j+1) (by omega),q (j+2) (by omega)]

end Rule30.CyclicScan
