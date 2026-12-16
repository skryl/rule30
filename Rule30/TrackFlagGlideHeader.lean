import Rule30.TrackFlagGlideResult

/-! Both fixed universal tables start with the same appendant.
At every strobe, four cells just past the source have values 0111.
This supplies an anchor two cells east of the source. The five current
offsets are now 0,2,3,4,5 and the previous offsets lie in −1 through 8. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead.Serial (fires)
open Pulse (Word)
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

def preface : Word :=
  [false,false,true,false,false,false,false,false,false,false,false,false]

def Starts (p : CTS.Program) := ∃i : Fin p.size,i.val=0 ∧ p.rules i=preface

theorem firstRule (w : Word) : Starts (Shape.table w) :=
  ⟨⟨0,(Shape.table w).positive⟩,rfl,rfl⟩

variable {p : CTS.Program}

theorem lead (h : Starts p) (n : Nat) (l : n<5) :
    (panel p).e.seed (↑n+1)=(Queue.signals preface).testBit n := by
  obtain ⟨i,e,r⟩ := h
  have a := Queue.enough p i
  rw [r] at a
  have b : 5≤(Queue.signals preface).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have c : n<(Queue.data p).length := by
    rw [Queue.length]
    exact Nat.lt_of_lt_of_le (show n<Queue.width p by omega)
      (Nat.le_mul_of_pos_right _ p.positive)
  change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) (↑n+1)=_
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),Int.add_sub_cancel,Int.toNat_ofNat,
    Watched.pack_bit]
  have f := Queue.cell p i n (by omega)
  rwa [e,Nat.mul_zero,Nat.zero_add,r] at f

theorem fixedHeader (p : CTS.Program) (w : Word) (u : Nat) (i : Int) (l : 0≤i) :
    (panel p).after ((Queue.code p).row w) u i=
      localRule ((panel p).e.seed i) ((panel p).e.seed (i+1)) ((panel p).e.seed (i+2)) := by
  let q := panel p
  have r : q.source=(-2:Int) := rfl
  have z : q.tap 0<i := by have := (q.geometry 0).2.1;omega
  have a := q.periodic 0 0 (Queue.launch 0 w+u) i z
  rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add] at a
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,q.clock,a,q.fromSeed,Nat.mul_zero,
    Nat.zero_add,Ruler.frame,run,run,step,Int.natCast_one,Int.add_sub_cancel,
    show i+1+1=i+2 by omega]

theorem localAnchor (h : Starts p) : Anchor p 2 := by
  intro w u j g
  have z : (panel p).source+2=(0:Int) := rfl
  have a : (panel p).e.seed 0=true := by
    change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) 0=true
    rw [HeadSplit.header,if_pos (.inl rfl)]
  have b : (panel p).e.seed 1=false := lead h 0 (by decide)
  have c : (panel p).e.seed 2=true := lead h 1 (by decide)
  have d : (panel p).e.seed 3=false := lead h 2 (by decide)
  have e : (panel p).e.seed 4=false := lead h 3 (by decide)
  have f : (panel p).e.seed 5=true := lead h 4 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rw [z,fixedHeader _ _ _ _ (by decide),fixedHeader _ _ _ _ (by omega)]
  rcases g with rfl|rfl|rfl <;> simp [a,b,c,d,e,f,localRule]

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ fires (signalAt 2 Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (result (localAnchor (firstRule Fixed.P)) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ fires (signalAt 2 Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (result (localAnchor (firstRule Twin.Fixed.P)) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Glide
