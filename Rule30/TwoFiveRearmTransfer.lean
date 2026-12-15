import Rule30.TwoFiveRearmCompare

/-! Conditional subtraction at the final opening. The raw borrow
out and its guard occupy the same two-ray interface as the input. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction (second strike prepared)
open Direction.Cascade (Train Digit mirrored)
open Ruler (frame)

structure Command where
  count : Nat
  k : Nat
  a : Nat
  small : a<4^(k+1)
  deriving DecidableEq, Repr

def Command.apply (d : Command) (b : Bool) := !b && decide (d.a=0)
def Command.ticks (d : Command) := duration d.count d.k
def Command.ray (d : Command) := Transfer.floorRay d.k

def Loaded (x : Row) (d : Command) :=
  Armed x d.count ∧ Transfer.Installed (inlet x d.count) (Joint.low d.k d.a) (Joint.digits d.k d.a)

def port (x : Row) (d : Command) := frame x d.ticks d.ray

structure Step (x : Row) (d : Command) : Prop where
  signed : ∀ i≤d.count,
    let y := inlet x i
    second (frame y 24)=1 ∧
    frame y 5911 200=hit x d.count i ∧
    second (frame y 5922)=1-(hit x d.count i).toNat
  before : mirrored (Transfer.opening (inlet x d.count) d.k) (d.k+1)=d.a
  after : mirrored (Transfer.closing (inlet x d.count) d.k) (d.k+1)+
      (!x (pin d.count)).toNat=d.a+4^(d.k+1)*(port x d).toNat
  borrow : port x d=d.apply (x (pin d.count))
  guard : frame x d.ticks (d.ray+1)=true

variable {x : Row} {d : Command} {n k i : Nat}

theorem Armed.signed (h : Armed x n) (le : i≤n) :
    second (frame (inlet x i) 24)=1 ∧ frame (inlet x i) 5911 200=hit x n i ∧
    second (frame (inlet x i) 5922)=1-(hit x n i).toNat := by
  have base := Direction.loadCount.ready n false true false
  have eq (j : Int) (lo : 184≤j) (hi : j<201) :
      frame (inlet x i) 24 j=frame (Direction.loadCount n false true false) (129280*i+24) j := by
    have cmp := base.1.sameLower (prepared.edge false true false) base.2 (129280*i+24)
      (by unfold Direction.count;omega) _ hi
    rw [inlet,opening,Ruler.add,←Ruler.add (frame x 43),h.quiet _ (by unfold strike;omega) _ hi,
      Ruler.same h.standard _ j lo,cmp]
  have g := Direction.gateRead (h.gate le)
  have p := h.pulse le
  rw [strike,Ruler.add _ (129280*i),←Ruler.add _ 43,←Ruler.add _ 5910] at g
  rw [strike,Nat.add_assoc,Ruler.add _ (129280*i),←Ruler.add _ 43] at p
  refine ⟨?_,p,?_⟩
  · rw [second,eq 185 (by decide) (by decide),eq 184 (by decide) (by decide)]
    exact base.opening le
  change second (frame (frame x (43+129280*i)) (5910+12))=_
  rw [g]
  cases hit x n i <;> decide

theorem Loaded.live (h : Loaded x d) :
    Joint.Live (twin x d.count d.k) d.k d.a (x (pin d.count)).toNat := by
  constructor
  · rw [Joint.length]
    exact twin.timer ..
  intro j lo hi
  by_cases lt : j<184
  · exact (if_pos lt).trans (h.2 j lo hi)
  exact ((twin.timer x d.count d.k).2 j (by omega) hi).trans
    (Transfer.template.top _ _ _ (by omega)).symm

private theorem lastGuard {y : Row} {j : Int} {ds : List Digit}
    (t : Train y j ds) (g : y (j+1)=true) :
    frame y (8*ds.length) (j-16*ds.length+1)=true := by
  induction ds generalizing y j with
  | nil => simpa [Ruler.origin] using g
  | cons a ds ih =>
    obtain ⟨u,v⟩ := t
    rw [List.length_cons,show 8*(ds.length+1)=8+8*ds.length by omega,Ruler.add,
      show j-16*↑(ds.length+1:Nat)+1=j-16-16*↑ds.length+1 by omega]
    exact ih v u.run.2.2

private theorem agree (h : Loaded x d) :
    let z := inlet x d.count
    let y := twin x d.count d.k
    Transfer.opening z d.k=Transfer.opening y d.k ∧
    Transfer.closing z d.k=Transfer.closing y d.k ∧
    port x d=Transfer.overflow y d.k ∧
    frame x d.ticks (d.ray+1)=true := by
  let z := inlet x d.count
  let y := twin x d.count d.k
  have low (i : Int) (hi : i<170) : frame z 5930 i=frame y 5930 i := by
    rw [show 5930=5922+8 by decide,Ruler.add z,Ruler.add y]
    apply light_cone
    exact fun j _ top => h.1.twinEnd d.k _ (by omega)
  obtain ⟨_,_,_,_,_,_,guard,train⟩ := Transfer.Active.foreground h.live (Nat.zero_le _)
  rw [Nat.mul_zero,Ruler.origin] at guard train
  have tr : Train (frame z 5930) 166 (Joint.digits d.k d.a) :=
    train.copy (fun _ _ hi => low _ (by omega)) ((low _ (by decide)).trans guard)
  obtain ⟨op,flag,balance⟩ := tr.correct
  obtain ⟨op',flag',balance'⟩ := train.correct
  rw [flag,low 166 (by decide),Joint.length] at balance
  rw [flag',Joint.length] at balance'
  have close := Nat.add_right_cancel (balance.trans balance'.symm)
  have current : Transfer.value z=Transfer.value y := by
    unfold Transfer.value y twin
    rw [if_pos (by decide),if_pos (by decide)]
  have final : Transfer.value (frame z 5922)=Transfer.value (frame y 5922) := by
    unfold Transfer.value z y
    rw [h.1.twinEnd d.k 183 (by decide),h.1.twinEnd d.k 182 (by decide)]
  have last := lastGuard tr ((low _ (by decide)).trans guard)
  rw [Joint.length] at op op' flag flag' last
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change Transfer.opening z d.k=Transfer.opening y d.k
    rw [Transfer.opening,Transfer.opening,op,op',current]
  · change Transfer.closing z d.k=Transfer.closing y d.k
    rw [Transfer.closing,Transfer.closing,close,final]
  · rw [port,Command.ticks,duration,Ruler.add x,Ruler.add _ 5930]
    change Direction.Cascade.last (frame z 5930) 166 d.k=
      Direction.Cascade.last (frame y 5930) 166 d.k
    rw [flag,flag',low _ (by decide)]
  rw [Command.ticks,duration,Ruler.add x,Ruler.add _ 5930]
  exact last

theorem Loaded.step (h : Loaded x d) : Step x d := by
  obtain ⟨a,b,c,g⟩ := agree h
  have u := (Joint.add h.live d.small (Nat.zero_le _)).2.2.2.1
  have v := Joint.subtract h.live d.small (Nat.zero_le _)
  simp only [Joint.start,Nat.mul_zero,Ruler.origin] at u v
  have eq : decide (0=(x (pin d.count)).toNat)=(!x (pin d.count)) := by
    cases x (pin d.count) <;> decide
  refine ⟨fun i le => h.1.signed le,?_,?_,?_,g⟩
  · rw [a,u,Joint.actual d.small]
  · rw [b,c,←eq,v.1]
  rw [c,v.2,Joint.flag,eq,Command.apply]

end Rule30.Two.Feedback.Five.Rearm
