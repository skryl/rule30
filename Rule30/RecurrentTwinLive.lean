import Rule30.RecurrentTwinCheck

/-!
Both visits can be used as the input row. Each admits either
or both cells changed independently. After either choice a third
independent change can invert the output. Its actual value sets the
incoming bit of the next visit.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet)

def view (x : Row) (w : Bool) (e : Pair) := mark (Ruler.frame x (stage w)) w e
def Live (z y : Row) (w : Bool) := ∃ x c g e, Start x y c g ∧ z = view x w e
def gateRow (z : Row) (w r : Bool) := Dual.mark (Ruler.frame z (65-stage w)) (-23) r
def advanceRow (z : Row) (w r : Bool) (d : Nat) : Row :=
  fun i => Ruler.frame (gateRow z w r) (13*d-65) (i-19*(d:Int))
def Good (d : Nat) := 48 ≤ d ∧ d%8=4

theorem lengths (w : Bool) : 47 ≤ stage w ∧ stage w ≤ 51 := by cases w <;> decide

theorem ordinary (x : Row) (w : Bool) : view x w quiet = Ruler.frame x (stage w) := rfl

theorem path (x : Row) (w : Bool) (e : Pair) (r : Bool) :
    gateRow (view x w e) w r = out x w e r := by
  cases w
  · change Dual.mark (Ruler.frame (first x false e) (4+14)) (-23) r = _
    rw [Ruler.add]
    rfl
  · change Dual.mark (Ruler.frame (mark (Ruler.frame x (47+4)) true e) 14) (-23) r = _
    rw [Ruler.add]
    rfl

theorem twice (x : Row) (w : Bool) (e h : Pair) :
    mark (mark x w e) w h = mark x w (both e h) := by
  have : snd w ≠ -2 := by cases w <;> decide
  unfold mark
  rw [Couple.distinct_bits _ (snd w) (-2) _ _ this,Couple.bit_twice,Couple.bit_twice]
  rfl

theorem quiet_result (w : Bool) (c : Pair) (g : Bool) : current w c g quiet = source w c g := by
  simp [current,both,quiet]

variable {x y z : Row} {w : Bool} {c : Pair} {g : Bool} {d : Nat}

theorem Start.view (a : Start x y c g) (w : Bool) (e : Pair) :
    Live (Twin.view x w e) y w := ⟨_,_,_,_,a,rfl⟩

theorem Start.stored (a : Start x y c g) (w : Bool) (e : Pair) :
    Twin.stored (Twin.view x w e) w = current w c g e := by
  cases w
  · exact (a.writes false e).1
  · have p := (a.writes true e).2
    rw [(a.writes true e).1] at p
    change Twin.stored (mark (Ruler.frame x (47+4)) true e) true = _
    rw [Ruler.add]
    simpa only [second,first,early,late,if_pos,quiet_mark,current,source,both,quiet,Bool.xor_false] using p

theorem Start.normal (a : Start x y c g) (w : Bool) :
    Twin.stored (Ruler.frame x (stage w)) w = source w c g := by
  rw [← ordinary,a.stored,quiet_result]

theorem Start.target (a : Start x y c g) (w : Bool) (e : Pair) :
    Twin.view x w e (-23) = c.2 := by
  cases w
  · exact (a.targets false e).1
  · change mark (Ruler.frame x (47+4)) true e (-23) = _
    rw [Ruler.add]
    exact (a.targets true e).2

theorem Start.fresh (a : Start x y c g) (w : Bool) :
    Ruler.frame x (stage w) (-23) = c.2 := a.target w quiet

theorem Live.marked (a : Live z y w) (h : Pair) : Live (mark z w h) y w := by
  obtain ⟨x,c,g,e,b,rfl⟩ := a
  exact ⟨_,_,_,both e h,b,twice _ _ _ _⟩

theorem Live.read (a : Live z y w) (r : Bool) :
    gateRow z w r (-23) = ((z (-23) ^^ law (stored z w)) ^^ r) := by
  obtain ⟨x,c,g,e,b,rfl⟩ := a
  rw [path,b.stored,b.target]
  exact (b.result w e r).1

theorem Live.echo (a : Live z y w) (r : Bool) :
    Ruler.frame (gateRow z w r) (37-(65-stage w)) (report w) = gateRow z w r (-23) := by
  obtain ⟨x,c,g,e,b,rfl⟩ := a
  rw [path]
  cases w
  · exact (b.result false e r).2.1
  · exact (b.result true e r).2.2

theorem Live.report (a : Live z y w) :
    Ruler.frame z 37 (Twin.report w) = (z (-23) ^^ law (stored z w)) := by
  have b := a.echo false
  have := lengths w
  rw [a.read,Bool.xor_false] at b
  change Ruler.frame (Ruler.frame z (65-stage w)) _ _ = _ at b
  rwa [← Ruler.add,show 65-stage w+(37-(65-stage w))=37 by omega] at b

theorem Live.next (a : Live z (Line.clock (d-48) y) w) (ok : Good d) (r : Bool) :
    Line.At (advanceRow z w r d) y (tag (gateRow z w r (-23))) := by
  have t : Line.At (settled (gateRow z w r)) (Line.clock (d-48) y)
      (tag (!(gateRow z w r (-23)))) := by
    obtain ⟨x,c,g,e,b,rfl⟩ := a
    rw [path]
    exact b.packet w e r
  have l := ok.1
  have j := ok.2
  have z0 := t.skip
  have eq (b : Bool) : advance (tag (!b)) (d-48) = tag b := by
    cases b <;> apply Fin.ext <;> simp [tag,advance] <;> omega
  have back : frame (settled (gateRow z w r)) (d-48) = advanceRow z w r d := by
    funext i
    unfold frame settled advanceRow
    rw [translate,show run (Ruler.frame (gateRow z w r) 559) (13*(d-48))
        (i-6*↑(d-48:Nat)-912) = Ruler.frame (Ruler.frame (gateRow z w r) 559)
        (13*(d-48)) (i-19*(d:Int)) by rw [Ruler.frame];congr 1;omega,← Ruler.add]
    congr 1
    omega
  rwa [eq,back] at z0

theorem ordinary_advance (x : Row) (w : Bool) (ok : Good d) :
    advanceRow (Ruler.frame x (stage w)) w false d = frame x d := by
  have := ok.1
  have := lengths w
  funext i
  change Ruler.frame (Ruler.frame (Ruler.frame x (stage w)) (65-stage w)) _ _ = _
  rw [← Ruler.add,← Ruler.add,Ruler.frame,frame]
  congr 1 <;> omega

end Rule30.Recurrent.Twin
