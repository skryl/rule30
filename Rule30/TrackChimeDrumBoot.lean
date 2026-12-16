import Rule30.TrackChimeDrumSync

/-! No input-dependent delay length has to be supplied at startup.
Scan one unary length prefix and then the actual bits. Both timing
channels start with the fixed table's constant empty-input length. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false
set_option maxHeartbeats 300000

structure Twins where
  first : Nat
  second : Nat
  world : Scene

/-- Both bins are filled together, two units per external tick. -/
def double : Nat → Nat → Nat → Scene → Twins
  | 0,a,b,z => ⟨a,b,z⟩
  | n+1,a,b,z => double n (a+2) (b+2) (tick z)

def raise : Word → Nat → Nat → Scene → Twins
  | [],a,b,z => ⟨a,b,z⟩
  | _::v,a,_,z =>
    let t := double a 0 0 z
    raise v t.first t.second t.world

def seed (p : CTS.Program) := Cone.half p [] 0

/-- Consume a fixed delay, the unary input length, the literal tape,
and 75 head transfers. Together they land on the first opening. -/
def boot (p : CTS.Program) (w : Word) (x : Row) : Device p :=
  let v := transfer false (seed p) 0 ⟨x,Ray.east 0 (-1)⟩
  let t := raise w v.1 (seed p) v.2
  let u := write w t.second t.world
  let h := repeatDelay 75 t.first u.2
  ⟨⟨0,p.positive⟩,h.1,u.1,h.2⟩

theorem doubleTime (n a b : Nat) (z : Scene) :
    double n a b z=⟨a+2*n,b+2*n,wait z n⟩ := by
  induction n generalizing a b z with
  | zero => simp [double,wait]
  | succ n ih =>
    rw [double,ih,first,Nat.mul_succ]
    congr 1 <;> omega

theorem raised (w : Word) (q : Nat) (z : Scene) :
    raise w q q (wait z q)=⟨2^w.length*q,2^w.length*q,wait z (2^w.length*q)⟩ := by
  induction w generalizing q with
  | nil => simp [raise]
  | cons b w ih =>
    simp only [raise,doubleTime,Nat.zero_add,plus,show q+q=2*q by omega]
    rw [ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc]

theorem unit (p : CTS.Program) (w : Word) :
    2^w.length*seed p=Cone.half p w 0 := by
  simp only [seed,Cone.half,Cone.period,TrackOrigin.scale,List.length_nil,Nat.pow_add,Nat.mul_assoc,Nat.pow_zero,Nat.one_mul]

theorem loaded (p : CTS.Program) (w : Word) (x : Row) :
    boot p w x=ready p w (Cone.half p w 0) x := by
  simp only [boot,ready,timed,Bool.false_eq_true,if_false,Nat.one_mul,Nat.zero_add,
    raised,unit,written,total,plus]
  congr 2
  omega

end Rule30.TrackChime.Drum
