import Rule30.CompassGrowthCounterRacePairTagShiftEchoLogic

/-!
An actual finite receiver. The clock register and the three
data registers are all at most thirteen samples wide. Six
persistent bits hold parity, the previous two gates and the
three closed latches. The receiver has no size or date input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo


structure Flags where
  odd : Bool
  prevX : Bool
  prevY : Bool
  shutX : Bool
  shutY : Bool
  shutZ : Bool

structure Feed where
  clock : Nat → Column.Token
  x : Stream
  y : Stream
  z : Stream

def feed (r : Nat → Row) (n m c : Nat) : Feed :=
  ⟨Payload.Cut.tap r,Payload.Cut.wire r (station n m c 0),
    Payload.Cut.wire r (station n m c 1),Payload.Cut.wire r (station n m c 2)⟩

def advanceFlags (f : Feed) (t : Nat) (s : Flags) : Flags :=
  ⟨!s.odd,(Payload.sample f.x t s.shutX).isSome,(Payload.sample f.y t s.shutY).isSome,
    s.shutX || f.x (t+2),s.shutY || f.y (t+2),s.shutZ || f.z (t+2)⟩

def lookup (f : Feed) (t : Nat) (s : Flags) (tilt : Bool) :=
  let u := advanceFlags f t s
  let p := filler s.odd s.prevX s.prevY s.shutY (Payload.sample f.y (t+11) u.shutY).isSome
  select tilt (Payload.sample f.x t s.shutX) (Payload.sample f.y t s.shutY) (Payload.sample f.z (t+11) u.shutZ) p

def registers (f : Feed) : Nat → Flags
  | 0 => ⟨false,false,false,false,false,false⟩
  | t+1 =>
    let s := registers f t
    match f.clock t with
    | .firstRead _ => advanceFlags f t s
    | _ => s

def report (f : Feed) (t : Nat) :=
  match f.clock t with
  | .firstRead a => some (lookup f t (registers f t) (!a))
  | _ => none

def previous (f : Stream) : Nat → Bool
  | 0 => false
  | g+1 => (packet f g).isSome

def flags (f : Feed) (g : Nat) : Flags :=
  ⟨decide (g%2=1),previous f.x g,previous f.y g,closed f.x g,closed f.y g,closed f.z g⟩

def Timely (f : Feed) (c : Nat) (b : Bool) (t : Nat) :=
  ∀u≤t,f.clock u=Payload.pulse u (turn c b u)

variable {n m c g i t : Nat} {b : Bool} {f : Feed} {v : Stream}

theorem progression (f : Feed) (g : Nat) :
    advanceFlags f (11*g) (flags f g)=flags f (g+1) := by
  have h : (!decide (g%2=1))=decide ((g+1)%2=1) := by
    apply Bool.eq_iff_iff.mpr;simp;omega
  rw [advanceFlags,flags,flags,previous,previous]
  simp only [h]
  rfl

theorem local_lookup (f : Feed) (g : Nat) (b : Bool) :
    lookup f (11*g) (flags f g) b=decode f.x f.y f.z g b := by
  rw [lookup,progression,decode,padFlag,flags,flags]
  cases g with
  | zero => rfl
  | succ g =>
    rw [previous,previous,Nat.add_sub_cancel,←show 11*(g+1+1)=11*(g+1)+11 by omega]
    rfl

theorem stay (a : Timely f c b (11*g+i)) (h : i<11) (d : 0<i) :
    registers f (11*g+i)=advanceFlags f (11*g) (registers f (11*g)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [←Nat.add_assoc,registers,a _ (by omega),Payload.pulse]
    by_cases k : i=0
    · rw [k,Nat.add_zero,if_pos (by omega)]
    rw [if_neg (by omega),ih (fun _ l => a _ (by omega)) (by omega) (by omega)]
    by_cases x : (11*g+i)%11=1
    · rw [if_pos x]
    rw [if_neg x]

theorem boundary (a : Timely f c b (11*g)) :
    registers f (11*g)=flags f g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have p := stay (g:=g) (i:=10) (b:=b) (c:=c) (f:=f) (fun _ l => a _ (by omega))
      (by decide) (by decide)
    rw [show 11*(g+1)=11*g+10+1 by omega,registers,a _ (by omega),Payload.pulse,
      if_neg (by omega),if_neg (by omega),p,ih (fun _ l => a _ (by omega)),progression]

theorem boundary_report (a : Timely f c b (11*g)) :
    report f (11*g)=some (decode f.x f.y f.z g (turn c b (11*g))) := by
  rw [report,a _ (Nat.le_refl _),Payload.pulse,if_pos (by omega),boundary a]
  simp [local_lookup]

theorem installed (a : ready n m c b v) (h : active m c b t) :
    Timely (feed (run (board n m c b v)) n m c) c b t := by
  intro u l
  exact clock a.1 v (h.imp_right (by omega))

theorem all_ticks (a : ready n m c b v) (h : active m c b t) :
    report (feed (run (board n m c b v)) n m c) t=
      if t%11=0 then some (want c m b v (t/11)) else none := by
  by_cases p : t%11=0
  · rw [if_pos p]
    obtain ⟨g,rfl⟩ : ∃g,t=11*g := ⟨t/11,by omega⟩
    rw [boundary_report (installed a h),show 11*g/11=g by omega]
    exact congrArg some (content a g)
  rw [report,installed a h _ (Nat.le_refl _),Payload.pulse,if_neg p,if_neg p]
  by_cases x : t%11=1 <;> simp [x]

theorem commands (a : ready n m c b v) (h : openGroup c m b g) :
    let f := feed (run (board n m c b v)) n m c
    ∃w,report f (11*g)=some w ∧ w.length=6 ∧
      ∀i<6,(source (input c m b v) (6*g+i)).tape.head?=w[i]? := by
  have p : active m c b (11*g) := h.imp_right (by unfold stopTime;omega)
  refine ⟨want c m b v g,?_,six ..,fun _ d => ordinary a.1 v h d⟩
  rw [all_ticks a p,if_pos (by omega),show 11*g/11=g by omega]

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
