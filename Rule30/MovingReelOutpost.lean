import Rule30.MovingReelReceiver

/-! A finite patch with an alternating western field and arbitrary
eastern continuation. The three remote operands occupy exactly
three independent physical sites. -/
namespace Rule30.MovingReel
open ForwardLoom.Braid (view)

def connect (m : Nat) (a : Bool) (s : Register) (e : Row) :=
  assign (fun i => if i<sourceSite m then remote m a decoder (i-sourceSite m) else e i)
    (sourceSite m) s.a s.b s.c

def outpost (m : Nat) (a b c d : Bool) := connect m a ⟨b,c,d⟩ (fun _ => false)

theorem connect.wired (m : Nat) (a : Bool) (s : Register) (e : Row) :
    Wired (connect m a s e) decoder m a s := by
  constructor
  · intro i l
    rw [view,connect,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show sourceSite m+i-sourceSite m=i by omega]
  have q := rawHolds (view (connect m a s e) (sourceSite m))
  simp [view,connect,assign,show sourceSite m+2≠sourceSite m by omega,
    show sourceSite m+1≠sourceSite m by omega] at q
  exact q

theorem connect.unchanged (m : Nat) (a : Bool) (s r : Register) (e : Row)
    (i : Int) (l : i<sourceSite m ∨ sourceSite m+2<i) :
    connect m a s e i=connect m a r e i := by
  simp only [connect,assign,if_neg (show i≠sourceSite m by omega),
    if_neg (show i≠sourceSite m+1 by omega),if_neg (show i≠sourceSite m+2 by omega)]

theorem connect.field (m : Nat) (a : Bool) (s : Register) (e : Row) :
    (∀ i≤(-948:Int)-5*↑(wallTime m),connect m a s e i=wall i) ∧
    (∀ i>sourceSite m+2,connect m a s e i=e i) := by
  constructor
  · apply wall.back
    intro i l
    rw [(connect.wired m a s e).finalRow i (by omega),endTape,if_pos l]
  intro i l
  rw [connect,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem Wired.physical {x : Row} {m : Nat} {a : Bool} {s : Register}
    (g : Wired x decoder m a s) (t : Nat) :
    lamp.fires (run x t) ↔ t=markTime m ∧
      run x (receiveTime m+14) (-6)=false := by
  rw [g.spatial,g.nand.2.2.2]
  simp

theorem outpost.signal (m : Nat) (a b c d : Bool) (t : Nat) :
    let x := outpost m a b c d
    (lamp.fires (run x t) ↔ t=1122+4*m ∧ a=true ∧ rule b c d=true) ∧
    (watch x t ↔ t=1122+4*m ∧ a=true ∧ rule b c d=true) := by
  have h : Wired (outpost m a b c d) decoder m a ⟨b,c,d⟩ := connect.wired _ _ _ _
  dsimp only
  rw [h.spatial,h.vertical,show markTime m=1122+4*m by unfold markTime receiveTime;omega,
    Bool.and_eq_true]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem outpost.pair (m : Nat) :
    let x := outpost m true false true true
    let y := outpost m true true true true
    (∀ i,i≠sourceSite m+2 → x i=y i) ∧
    (∀ t,lamp.fires (run x t) ↔ t=1122+4*m) ∧
    (∀ t,¬lamp.fires (run y t)) := by
  constructor
  · intro i l
    simp only [outpost,connect,assign,if_neg l]
  constructor
  · intro t
    rw [(outpost.signal _ _ _ _ _ _).1]
    simp [show rule false true true=true by decide]
  intro t
  rw [(outpost.signal _ _ _ _ _ _).1]
  simp [show rule true true true=false by decide]

end Rule30.MovingReel
