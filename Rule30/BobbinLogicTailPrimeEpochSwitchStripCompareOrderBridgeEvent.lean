import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeChain

/-! At every intermediate station the literal transmitted register
controls the write to that station's fresh target. Later stations
cannot change this interaction. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (ray)

theorem physical {p : Port} {x : Row} {q s : Bool}
    (h : Latch.ready (p.atRow x) q s) (as : List Station) :
    Latch.acts (assemble p x as) p.time (offset p as+↑p.pos) q s := by
  have a : Latch.acts x p.time p.pos q s := by
    have e := Latch.along h 0
    simpa only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,
      Latch.state] using e
  have g (m : Nat) (i : Int) (l : m≤p.time+5) (b : 0<i) :
      ray (assemble p x as) m (offset p as+↑p.pos+i)=ray x m (↑p.pos+i) := by
    rw [Int.add_assoc]
    exact kept _ _ _ _ _ l (by omega)
  rw [Latch.acts,g _ _ (by omega) (by decide),g _ _ (by omega) (by decide),
    g _ _ (by omega) (by decide),g _ _ (by omega) (by decide),
    g _ _ (by omega) (by decide),g _ _ (by omega) (by decide),
    g _ _ (by omega) (by decide),g _ _ (by omega) (by decide),
    g _ _ (by omega) (by decide),g _ _ (by omega) (by decide),
    g _ _ (by omega) (by decide)]
  exact a

theorem station {p : Port} {x : Row} {q : Bool} (h : p.sends x q)
    (as : List Station) (a : Station) (bs : List Station) :
    let v := outlet (last p as) a
    Latch.acts (assemble p x (as++a::bs)) v.time (offset v bs+↑v.pos)
      (eval (result q as) a.program) a.bit := by
  rw [split,assemble]
  exact physical (written (linked h as) a) bs

def row (cs : List Cell) (q s : Bool) (as : List Station) :=
  assemble (start cs) (Latch.row cs q s) as

theorem first (cs : List Cell) (q s : Bool) (as : List Station) :
    let p := start cs
    Latch.acts (row cs q s as) p.time (offset p as+↑p.pos) (eval q cs) s :=
  physical (initialPort cs q s) as

theorem output (cs : List Cell) (q s : Bool) (as : List Station) :
    let p := start cs
    (last p as).sends (row cs q s as) (result (eval q cs) as) :=
  linked (initialPort cs q s).1 as

theorem left (cs : List Cell) (q s : Bool) (as : List Station) :
    Carrier.Agree (-14-15*↑(last (start cs) as).time) (row cs q s as) wall :=
  Port.west (output cs q s as)

theorem right (cs : List Cell) (q s : Bool) (as : List Station) (i : Int)
    (l : offset (start cs) as+2<i) : row cs q s as i=false := by
  have b := copied (start cs) (Latch.row cs q s) as (i-offset (start cs) as) (by omega)
  rw [show offset (start cs) as+(i-offset (start cs) as)=i by omega] at b
  exact b.trans (Latch.east _ _ _ _ (by omega))

theorem sole (cs : List Cell) (s : Bool) (as : List Station) (i : Int)
    (l : i≠offset (start cs) as+1) : row cs false s as i=row cs true s as i :=
  isolated _ _ _ _ _ (Latch.single cs s _ (by omega))

theorem literal (cs : List Cell) (q s : Bool) (as : List Station) :
    row cs q s as (offset (start cs) as+1)=q :=
  copied _ _ _ _ (by decide)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
