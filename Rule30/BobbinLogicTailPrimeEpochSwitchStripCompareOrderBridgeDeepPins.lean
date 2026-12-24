import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepUse

/-! Five literal sites enter the deep register's nonlinear gate.
Then two independent counts select a write using the recovered bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (Agree ray)

def origin : Port := ⟨0,0,by decide⟩

def row (n : Nat) (cs : List Cell) (s a b c d e : Bool) :=
  splice origin n (High.pins a b c d e) cs s

def startSite (n : Nat) : Int := 448*↑n+167

theorem time (n : Nat) : tick origin n=280*n := by
  simp only [tick,lead,origin]
  omega

theorem place (n : Nat) : distance origin n=448*↑n+58 := by
  simp only [distance,lead,origin]
  omega

theorem prepared (a b c d e : Bool) : record (origin.atRow (High.pins a b c d e)) := by
  have g (x : Row) : origin.atRow x=x := by funext j;simp [Port.atRow,origin,shift,ray,Rule30.run]
  rw [g]
  exact pins _ _ _ _ _

theorem input (n : Nat) (cs : List Cell) (s a b c d e : Bool) :
    let x := row n cs s a b c d e
    let j := startSite n
    x j=a ∧ x (j+1)=b ∧ x (j+2)=c ∧ x (j+3)=d ∧ x (j+4)=e := by
  have g (i : Int) (l : 0≤i) :
      row n cs s a b c d e (startSite n+i)=High.pins a b c d e (109+i) := by
    rw [row,splice,Channel.copy _ _ _ _ _ (by unfold startSite;omega),
      show (path origin n).distance=448*↑n+58 from place n,
      show startSite n+i-(448*↑n+58)=109+i by unfold startSite;omega]
  dsimp only
  have k := g 0 (by decide)
  rw [Int.add_zero] at k
  rw [k,g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fixed (n : Nat) (cs : List Cell) (s a b c d e a' b' c' d' e' : Bool)
    (i : Int) (l : i<startSite n ∨ startSite n+4<i) :
    row n cs s a b c d e i=row n cs s a' b' c' d' e' i := by
  by_cases h : i≤0
  · exact Channel.shared _ _ _ _ _ _ h
  rw [row,row,splice,splice,Channel.copy _ _ _ _ _ (by omega),
    Channel.copy _ _ _ _ _ (by omega),show (path origin n).distance=448*↑n+58 from place n]
  unfold startSite at l
  simp only [High.pins]
  split
  · rfl
  split
  · rfl
  repeat' rw [if_neg (by omega)]

theorem eastBlank (n : Nat) (cs : List Cell) (s a b c d e : Bool)
    (i : Int) (l : startSite n+4<i) : row n cs s a b c d e i=false := by
  unfold startSite at l
  rw [row,splice,Channel.copy _ _ _ _ _ (by omega),
    show (path origin n).distance=448*↑n+58 from place n]
  exact High.east _ _ _ _ _ _ (by omega)

theorem westWall (n : Nat) (cs : List Cell) (s a b c d e : Bool) :
    Agree (-14-15*↑((path origin n).next cs).time) (row n cs s a b c d e) wall :=
  Port.west (Channel.emit (received (prepared a b c d e) n) cs s)

theorem named (a b c d e : Bool) :
    High.answer (origin.atRow (High.pins a b c d e))=High.gate a b c d e := by
  have g (x : Row) : origin.atRow x=x := by funext j;simp [Port.atRow,origin,shift,ray,Rule30.run]
  rw [g]
  rfl

theorem write (n l r : Nat) (w s a b c d e : Bool) :
    let cs := [Order.write l r w]
    let x := row n cs s a b c d e
    let v := (path origin n).next cs
    let q := High.gate a b c d e
    let z := w ^^ (q && decide (r<l))
    report x (280*n+88) q ∧ Latch.acts x v.time v.pos z s ∧ v.sends x z := by
  let cs := [Order.write l r w]
  have h := prepared a b c d e
  have u := signal h n cs s
  have g := resume h n cs s
  have k (q : Bool) : eval q cs=(w ^^ (q && decide (r<l))) := writeNext _ _ _ _
  dsimp only at g
  rw [time,named] at u
  rw [named,k] at g
  exact ⟨u,g.2,g.1.1⟩

theorem single (n l r : Nat) (w s e : Bool) :
    let cs := [Order.write l r w]
    let x := row n cs s true true true false e
    let v := (path origin n).next cs
    let z := w ^^ (e && decide (r<l))
    x (startSite n+4)=e ∧ report x (280*n+88) e ∧ Latch.acts x v.time v.pos z s := by
  have h := write n l r w s true true true false e
  dsimp only at h
  rw [High.direct] at h
  exact ⟨(input _ _ _ _ _ _ _ _).2.2.2.2,h.1,h.2.1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
