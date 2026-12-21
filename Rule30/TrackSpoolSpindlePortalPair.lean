import Rule30.TrackSpoolSpindlePortalWrite

/-!
For any delay k>0 the initial pin chooses OR or NAND at the same
later visit, on two previously generated register operands. The
register is initialized at one of eight phases chosen only from
k and the two operand bits. It never sees the initial pin in the
encoder.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def paired (k : Nat) := script 1 ++ List.replicate (32*k) (Op.basic (true,true))
def preload (k : Nat) (b c : Bool) :=
  (2*b.toNat+4*c.toNat+8-(k+1)%8)%8
def inputRow (k : Nat) (a b c : Bool) := start (paired k) a (preload k b c)

theorem plus (u : Restart.State) (k : Nat) :
    Restart.Valid (List.replicate k (Op.basic (true,true))) u ∧
    (Restart.finish (List.replicate k (Op.basic (true,true))) u).1=u.1+k := by
  induction k generalizing u with
  | zero => simp [Restart.Valid,Restart.finish]
  | succ k ih =>
    rcases u with ⟨i,b⟩
    have g := ih ((Op.basic (true,true)).eval (i,b))
    rw [List.replicate_succ,Restart.Valid,Restart.finish,g.2]
    exact ⟨⟨by simp [Restart.Op.ok,Grid.Revisit.ClockRail.Machine.legal] <;> omega,g.1⟩,
      by simp [Restart.Op.eval,Grid.Revisit.ClockRail.Machine.step];omega⟩

theorem both (k : Nat) (a : Bool) :
    Restart.Valid (paired k) (0,a) ∧ Board.count (paired k) a=32*(k+a.toNat) := by
  obtain ⟨u,e⟩ := test 1 a (by decide)
  rw [Board.count] at e
  rw [Board.count,paired,Restart.valid_append,Restart.append,(plus _ _).2,e]
  exact ⟨⟨u,(plus _ _).1⟩,by cases a <;> simp <;> omega⟩

theorem chosen (k : Nat) (b c : Bool) :
    preload k b c<8 ∧ ∃m,value (preload k b c) (15*k)=2*m ∧
      Logic.lower m=b ∧ Logic.upper m=c := by
  refine ⟨Nat.mod_lt _ (by decide),value (preload k b c) (15*k)/2,?_⟩
  unfold preload value Logic.lower Logic.upper
  cases b <;> cases c <;> simp <;> omega

theorem compare (k : Nat) (a b c : Bool) :
    let v := paired k
    let r := preload k b c
    let y := stage v a r (15*k)
    let out := localAt v a r (visit (15*k)+9) (-17)
    lo 1 y=b ∧ hi 1 y=c ∧ y (-17)=false ∧ Signal.emitted y=(!a) ∧
    out=(if a then b || c else !(b && c)) ∧
    (Signal.trial y 8 (-17)≠out ↔ b=c) := by
  obtain ⟨h,e⟩ := both k a
  obtain ⟨_,m,w,u,r⟩ := chosen k b c
  have l : 15*k≤15*(k+a.toNat) := by omega
  obtain ⟨g,p,q⟩ := operands h e l w
  rw [u] at p
  rw [r] at q
  obtain ⟨_,d,f,t⟩ := write h e l w
  rw [p,q] at f t
  dsimp only
  refine ⟨p,q,g,?_,?_,t⟩
  · rw [d];cases a <;> simp <;> omega
  rw [f];cases a <;> simp <;> omega

theorem generated (k : Nat) (a b c : Bool) (h : 0<k) :
    let v := paired k
    let r := preload k b c
    let y := stage v a r (15*k-2)
    let z := stage v a r (15*k)
    let changed : Row := fun i=>if i= -15 then !(y i) else y i
    lo 1 z=(!lo 1 y) ∧ hi 1 z=(hi 1 y ^^ (!lo 1 y)) ∧
    hi 1 (Ruler.frame changed 64)=(!hi 1 z) := by
  obtain ⟨g,e⟩ := both k a
  obtain ⟨_,m,w,_,_⟩ := chosen k b c
  have f : value (preload k b c) (15*k-2)=2*(m-1) := by unfold value at *;omega
  have z := retainedBit g e (by omega : 15*k-2+2≤15*(k+a.toNat)) f
  rw [Nat.sub_add_cancel (by omega : 2≤15*k)] at z
  exact z

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
