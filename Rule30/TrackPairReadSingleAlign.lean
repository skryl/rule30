import Rule30.TrackPairReadSingleSound

/-! On every winning trial the same western portion of the master
header is visible at T−1. The preceding row is full, and its own
predecessor has exactly one high per three sites far enough west. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins snapshot winning plan)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000

def tape (p : CTS.Program) (w : Word) (e : Nat) :=
  frame ((Queue.code p).row w) (date p e-3)

variable {p : CTS.Program} {e f : Nat} {w : Word}

theorem reset (g : valid p e) (h : wins p w e) :
    ∀i,ray p e-1≤i → frame ((Queue.code p).row w) (date p e) i=frame (panel p).e.seed 1 i := by
  intro i l
  have a := Serial.deep (panel p) (TrackFlag.Walk.exponent e)
  have y : (panel p).source=(-2:Int) := rfl
  have q : (panel p).tap (TrackFlag.Walk.exponent e)<i := by
    have := big g
    have := small p e
    unfold ray depth span at l
    unfold TrackFlag.Walk.exponent at a ⊢
    omega
  have b := (panel p).periodic 0 (TrackFlag.Walk.exponent e) 3 i q
  rw [Nat.zero_add,Nat.mul_comm _ 3,(panel p).fromSeed 0,Nat.mul_zero,Nat.zero_add] at b
  rw [snapshot,winning g h]
  exact b

theorem seed (g : valid p e) (h : wins p w e) :
    ∀i,ray p e-1≤i → frame ((Queue.code p).row w) (date p e-1) i=(panel p).e.seed i := by
  have y := room p e
  apply TrackFlag.Walk.previous (k:=Queue.stop p)
  · rw [Nat.sub_add_cancel (by omega : 1≤date p e)]
    exact reset g h
  intro i a
  rw [Queue.encoded,show (panel p).e.seed i=false from HeadSplit.above _ _ _ a]
  exact (Pulse.dark (j:=Queue.stop p) (fun k l => Queue.outside p w k (.inr l)) _).2 i a

theorem shared (g : valid p e) (h : wins p w e) (k : valid p f) (j : wins p w f) :
    Shift.same (tape p w e) (tape p w f) (-10) := by
  have b : ∀u i,Queue.stop p<i → tape p w u i=false := by
    intro u
    rw [tape,Queue.encoded]
    exact (Pulse.dark (j:=Queue.stop p) (fun i l => Queue.outside p w i (.inr l)) _).2
  apply Shift.undo (k:=2) (b e) (b f)
  have := room p e
  have := room p f
  rw [tape,tape,←Ruler.add,←Ruler.add,show date p e-3+2=date p e-1 by omega,
    show date p f-3+2=date p f-1 by omega]
  intro i l
  rw [seed g h i (by unfold ray depth span;omega),seed k j i (by unfold ray depth span;omega)]

theorem previous (a : Begins p) (g : valid p e) (h : wins p w e) (i : Int)
    (l : ray p e-1≤i) (u : i<0) :
    localRule (tape p w e i) (tape p w e (i+1)) (tape p w e (i+2))=true := by
  have v := room p e
  rw [tape,←TrackFlag.Walk.update,show date p e-3+1=date p e-2 by omega]
  cases y : frame ((Queue.code p).row w) (date p e-2) i
  · have b := TrackFlag.Walk.cover (x:=(Queue.code p).row w) (t:=date p e-2)
      (r:=i) (-1-i).toNat y (fun j l' u' => by
        rw [show date p e-2+1=date p e-1 by omega,seed g h j (by omega),
          TrackFlag.Walk.west p j (by omega)])
    have c := b (-1) (by omega) (by omega)
    rw [one a] at c;contradiction
  rfl

theorem first (a : Begins p) (g : valid p e) (h : wins p w e) :
    ∃i : Nat,i<3 ∧ tape p w e (-8-↑i)=true := by
  have b := previous a g h (-10) (by unfold ray depth span;omega) (by decide)
  by_cases q : tape p w e (-10)=true
  · exact ⟨2,by decide,q⟩
  by_cases z : tape p w e (-9)=true
  · exact ⟨1,by decide,z⟩
  refine ⟨0,by decide,?_⟩
  rw [Bool.eq_false_iff.mpr q,show (-10:Int)+1= -9 by decide,Bool.eq_false_iff.mpr z] at b
  simpa [localRule,show (-10:Int)+2= -8 by decide] using b

theorem back (a : Begins p) (g : valid p e) (h : wins p w e) (i : Int)
    (l : ray p e-1≤i) (u : i+2<0) (v : tape p w e (i+3)=true) : tape p w e i=true := by
  have q := previous a g h (i+2) (by omega) (by omega)
  have r := previous a g h (i+1) (by omega) (by omega)
  have s := previous a g h i l (by omega)
  rw [show i+2+1=i+3 by omega,v] at q
  rw [show i+1+2=i+3 by omega,v] at r
  have y : tape p w e (i+2)=false := by simpa [localRule] using q
  have z : tape p w e (i+1)=false := by simpa [localRule] using r
  rw [y,z] at s
  simpa [localRule] using s

theorem aligned (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (-8-↑(phase p e))=true) :
    tape p w e (ray p e)=true := by
  let j : Int := -8-↑(phase p e)
  have go (n : Nat) (l : ray p e≤j-3*↑n) : tape p w e (j-3*↑n)=true := by
    induction n with
    | zero => simpa using v
    | succ n ih =>
      apply back a g h _ (by omega) (by unfold j;omega)
      rw [show j-3*↑(n+1:Nat)+3=j-3*↑n by omega]
      exact ih (by omega)
  have eq : j-3*↑(4*e+2+phase p e:Nat)=ray p e := by unfold j ray depth span;omega
  have y := go (4*e+2+phase p e) (by omega)
  rwa [eq] at y

end Rule30.TrackPairRead.Single
