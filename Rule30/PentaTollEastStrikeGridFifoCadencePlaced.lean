import Rule30.PentaTollEastStrikeGridFifoCadenceFront

/-! Move the complete original installation as a unit. The displacement
is linear in the ordinary tape length. The multiplier r is any positive
constant, and may be chosen to preserve the global western phase. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1400

def span (v : Word) := 7+v.length
def distance (r : Nat) (v : Word) := r*span v+span v
def encoding (r : Nat) := shift (install gate 0 7) (distance r)
def aligned (p : Period) := 2*p.bits.length-1

theorem allowed (p : Period) : 0<aligned p := by
  have := p.positive
  unfold aligned
  omega

theorem multiple (p : Period) (v : Word) :
    p.bits.length ∣ distance (aligned p) v := by
  have e : aligned p+1=2*p.bits.length := by
    have := p.positive
    unfold aligned
    omega
  rw [distance,←Nat.succ_mul,Nat.succ_eq_add_one,e,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

theorem west (v u : Word) (i : Int)
    (l : i+↑(distance (aligned (install gate 0 7).left) v)<(install gate 0 7).start v) :
    (encoding (aligned (install gate 0 7).left)).row v i=(install gate 0 7).row u i := by
  rw [encoding,shifted]
  have s : (install gate 0 7).start v=(install gate 0 7).start u := by
    dsimp only [install,Controller.install,Diagonal.Packets.Spatial.encode]
  exact phase (install gate 0 7) v u _ (multiple _ v) s i l

theorem terminal (r : Nat) (v : Word) (a : 0<r) :
    Front ((encoding r).row (v++[true])) (r*span (v++[true])) := by
  rw [encoding,shifted]
  have e : span (v++[true])=8+v.length := by
    rw [span,List.length_append,List.length_singleton];omega
  have d : distance r (v++[true])=r*span (v++[true])+(8+v.length) := by
    rw [distance];omega
  refine ⟨Nat.mul_pos a (by omega),?_,?_⟩
  · rw [translated,d,east fixed _ _ (by omega),
      show (-(↑(r*span (v++[true]):Nat):Int)+↑(r*span (v++[true])+(8+v.length):Nat)-8).toNat
        =v.length by omega,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  intro i b
  rw [translated,d]
  exact tail _ _ (by rw [List.length_append,List.length_singleton];omega)

def displacement (r k : Nat) := k+k/r
def request (r cut k t : Nat) (i : Int) :=
  query cut k t (i-↑(displacement r k))

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (r : Nat)

def contents := payload Track.Latch.Fixed.P (word p s)
def gap := r*span (contents p s)
def startRow := (encoding r).row (contents p s)
def recording := trace (startRow p s r)

theorem placed (a : 0<r) : Front (startRow p s r) (gap p s r) := by
  dsimp only [startRow,gap,contents]
  rw [literal]
  exact terminal _ _ a

theorem width (a : 0<r) : gap p s r/r=span (contents p s) :=
  Nat.mul_div_cancel_left _ a

theorem layout (a : 0<r) :
    startRow p s r=translated (fixedBoard p s).x (displacement r (gap p s r)) := by
  rw [startRow,encoding,shifted,displacement,width p s r a]
  dsimp only [distance,gap,contents,fixedBoard,board,image]

theorem cell (a : 0<r) (cut : Nat) (l : cut<2^gap p s r) (t : Nat) (i : Int) :
    let q := request r cut (gap p s r) t i
    cut<q ∧ recording p s r q=run (fixedBoard p s).x t i := by
  have h := measured (placed p s r a) l t (i-↑(displacement r (gap p s r)))
  refine ⟨h.1,h.2.trans ?_⟩
  rw [layout p s r a,moved,Int.sub_add_cancel]

theorem captured (a : 0<r) :
    Bare.unpack Track.Latch.Fixed.P (clip (fun i => (fixedBoard p s).x (8+↑i)) (gap p s r/r))=
      word p s := by
  let u := contents p s
  have q : (fun i : Nat => (fixedBoard p s).x (8+↑i))=(fun i : Nat => u[i]?.getD false) := by
    funext i
    dsimp only [fixedBoard,board,image,u,contents]
    rw [east fixed _ _ (by omega),show (8+(i:Int)-8).toNat=i by omega]
  rw [q,width p s r a]
  change Bare.unpack _ (clip _ (span u))=_
  rw [Bare.padded u _ (by unfold span;omega)]
  exact Bare.recovered _ _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
