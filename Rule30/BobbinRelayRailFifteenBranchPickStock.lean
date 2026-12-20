import Rule30.BobbinRelayRailFifteenBranchPickRun
import Rule30.BobbinRelayRailFifteenBranchNor

/-!
The selector leaves any requested continuation at the next count.
Two versions use the same front plate and differ only in how many
complete pulses are spent. The input never depends on the control.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def three := pulse15++(pulse15++pulse15)
def four := pulse15++three
def rear (s : Tape) := Rec.concat tailWord.testBit 358 s
def prepare (p : Tape) (s : Tape) := Rec.concat p 19 (fill cold (rear s))
def feed (s : Tape) := prepare start (fillTrace three s)
def spend (s : Tape) := prepare start (fillTrace four s)

variable {x s p : Tape} {n i : Nat} {b : Bool}

theorem store (h : At x n (line i)) (w : Window x n 19 (plate b))
    (t : drop x (n+19)=rear s) :
    Has x (n+377) (i+(3+b.toNat)) ∧ drop x (n+377)=s := by
  have e : Window x (n+19) 358 tailWord.testBit :=
    fun j l => (congrFun t j).trans (if_pos l)
  exact ⟨add h (splice w e),by rw [show n+377=n+19+358 by omega,Rec.split,t,rear,Rec.tail]⟩

theorem saved (t : drop x n=prepare p s) (e : state x (n+19)=cold) :
    drop (passes x 1) (n+19)=rear s := by
  change drop (scan x) (n+19)=_
  rw [handover,e,Rec.split,t,prepare,Rec.tail,unpack]

theorem emitStock (h : At x n (incoming b i)) (t : drop x n=prepare start s) :
    Has (passes x 1) (n+377) (i+(3+b.toNat)) ∧ drop (passes x 1) (n+377)=s := by
  have w : Window x n 19 start := fun j l => (congrFun t j).trans (if_pos l)
  obtain ⟨a,e⟩ := emit h w
  exact store (first h).2 a (saved t e)

theorem useThree (h : Has x n (i+(3+b.toNat))) (e : drop x n=fillTrace three s) :
    Loaded (passes x 45) n (i+b.toNat) s := by
  rw [show i+(3+b.toNat)=i+b.toNat+3 by omega] at h
  have r : At x n (three++train (i+b.toNat)) := h
  exact ⟨r.take.2,restore three r.take.1 e⟩

theorem useFour (h : Has x n (i+(3+b.toNat))) (e : drop x n=fillTrace four s)
    (ok : 0<i+b.toNat) :
    Loaded (passes x 60) n (i+b.toNat-1) s := by
  rw [show i+(3+b.toNat)=i+b.toNat-1+4 by omega] at h
  have r : At x n (four++train (i+b.toNat-1)) := h
  exact ⟨r.take.2,restore four r.take.1 e⟩

theorem advance (h : At x n (incoming b i)) (t : drop x n=feed s) :
    Loaded (passes x 46) (n+377) (i+b.toNat) s := by
  obtain ⟨a,e⟩ := emitStock h t
  rw [show 46=1+45 by decide,passes_add]
  exact useThree a e

theorem subtract (h : At x n (incoming b i)) (t : drop x n=spend s) (ok : 0<i+b.toNat) :
    Loaded (passes x 61) (n+377) (i+b.toNat-1) s := by
  obtain ⟨a,e⟩ := emitStock h t
  rw [show 61=1+60 by decide,passes_add]
  exact useFour a e ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
