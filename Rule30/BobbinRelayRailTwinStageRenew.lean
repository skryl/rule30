import Rule30.BobbinRelayRailTwinStageAndWaveRun

/-!
Any one cell of the current row controls a new forward marker. Each
adapter occupies nineteen rays, independent of the input and everything
east of it. Its two possible marker states reappear after four ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

inductive Op
  | keep
  | flip
  | clear
  | set
  deriving DecidableEq

def Op.eval : Op → Bool → Bool
  | .keep,b => b
  | .flip,b => !b
  | .clear,_ => false
  | .set,_ => true

def Op.word : Op → Nat
  | .keep => 0x6dede
  | .flip => 0x6dee0
  | .clear => 0x6dee8
  | .set => 0x6dedf

def Op.code (o : Op) (b : Bool) := 2*o.word+b.toNat
def adapter (o : Op) (s : Tape) :=
  Rec.concat o.word.testBit 19 (Repeat.unscan (pulse.take 4) s)

variable {x s : Tape} {n : Nat} {o : Op}

theorem readHead (h : drop x (n+1)=adapter o s) :
    Window x n 20 (o.code (x n)).testBit := by
  have q (o : Op) (b : Bool) (i : Fin 19) :
      o.word.testBit i.val=(o.code b).testBit (i.val+1) := by cases o <;> decide +revert +kernel
  intro i hi
  match i with
  | 0 => rw [Nat.add_zero];cases o <;> cases x n <;> rfl
  | i+1 =>
    rw [show n+(i+1)=n+1+i by omega]
    change drop x (n+1) i=_
    rw [h,adapter,Rec.concat,if_pos (by omega)]
    exact q o (x n) ⟨i,by omega⟩

theorem light (hn : 2≤n) (h : drop x (n+1)=adapter o s) :
    Future x (n+20) ((pulse.take 4).reverse++Turn.lead (o.eval (x n))) := by
  have check (o : Op) (b : Bool) :
      free 18 (Range.pack (o.code b) 18) ((pulse.take 4).reverse++Turn.lead (o.eval b))=true := by
    cases o <;> cases b <;> decide +kernel
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 u] at h ⊢
  exact free_ok (Range.inside (l:=18) (readHead h)) (check _ _)

theorem release (hn : 2≤n) (h : drop x (n+1)=adapter o s) :
    Primed (steps x 4) (n+20) pulse 0 (Turn.lead (o.eval (x n))) ∧
    drop (steps x 4) (n+20)=s := by
  obtain ⟨b,t⟩ := Live.split (light hn h)
  refine ⟨⟨rfl,b,rfl,t⟩,?_⟩
  change trace (steps x 4) (n+20) 4=pulse.take 4 at b
  rw [Repeat.before,b,show n+20=n+1+19 by omega,Rec.split,h,adapter,Rec.tail,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
