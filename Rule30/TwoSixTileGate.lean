import Rule30.TwoSixTile

/-!
In the opposite direction, the low bit of the current digit and
the upper pair of the previous digit meet in one cone. The two
possible divisions use the same cells shifted by a whole tile.
-/
namespace Rule30.Two.Six.Tile

def region (d a : Nat) : Row := fun j =>
  if j<15 then field backward d j else field backward a (j-15)

set_option maxHeartbeats 1600000 in
private theorem join_table (d a : Fin 6) :
    join (run (region d.val a.val) 7) 0=3*(d.val%2)+a.val/2 := by
  decide +revert +kernel

variable {x : Row} {o : Int} {a d : Nat}

theorem merge (h : Fits x o backward d) (z : Fits x (o+15) backward a)
    (v : d<6) (r : a<6) : join (run x 7) o=3*(d%2)+a/2 := by
  have e (j : Int) (l : 0≤j) (b : j<30) : x (o+j)=region d a j := by
    rw [region]
    split
    · exact h j l (by omega)
    rw [show o+j=o+15+(j-15) by omega,z _ (by omega) (by omega)]
  have f (i : Int) (lo : 14≤i) (hi : i≤16) := cone x (region d a) o i 7
    (fun j u w => e j (by omega) (by omega))
  rw [join,raw,f 16 (by decide) (by decide),f 14 (by decide) (by decide),
    f 15 (by decide) (by decide)]
  exact join_table ⟨d,v⟩ ⟨a,r⟩

def code : Mode → Nat
  | .stay => keep
  | .twice | .third => forward
  | .triple | .half => backward

/-- Only coordinates vary by mode. Each result uses three raw bits. -/
def read (x : Row) (o : Int) : Mode → Nat
  | .stay => same x o
  | .twice => 2*trit x o+bit x (o+15)
  | .triple => join x o
  | .half => join x (o-15)
  | .third => bit x o+2*trit x (o-15)

theorem action {b c e : Nat} {m : Mode}
    (u : Fits x (o+15) (code m) a) (v : Fits x o (code m) b)
    (w : Fits x (o-15) (code m) c) (y : Fits x (o-15-15) (code m) e)
    (ha : a<6) (hb : b<6) (hc : c<6) :
    read (run x 7) o m=gate m a b c := by
  cases m with
  | stay => exact retain v w hb
  | twice =>
    have g := split u (by rw [Int.add_sub_cancel];exact v) ha
    rw [read,gate,g.1,(split v w hb).2]
  | triple => exact merge v u hb ha
  | half =>
    have g := merge w (by rw [Int.sub_add_cancel];exact v) hc hb
    rw [read,gate,g,Nat.add_comm]
  | third => rw [read,gate,(split v w hb).1,(split w y hc).2]

end Rule30.Two.Six.Tile
