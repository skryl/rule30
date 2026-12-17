import Rule30.TrackLyricWestProbeTapsStore

/-! Every interior timer cell runs the same update. A new
computation with empty exterior has finite support at each tick. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1600

structure Lane (p : CTS.Program) where
  axis : Axis
  scout : Scout p
  store : Store p

variable {p : CTS.Program} {a g : Signal}

def lane (p : CTS.Program) (a g : Signal) (t x : Nat) : Lane p :=
  ⟨axis a t x,scout p a g t x,store p a g t x⟩
def update (base anchor slow : Bool) (l c r : Lane p) : Lane p :=
  let y := moveAxis base anchor l.axis c.axis
  let z := moveScout base slow l.axis y l.scout c.scout r.scout
  ⟨y,z,moveStore base l.axis y l.scout z l.store c.store r.store⟩

theorem advance (p : CTS.Program) (a g : Signal) (t x : Nat) :
    update (decide (x=0)) (a (t+1)) (g (t+1)) (lane p a g t (x-1)) (lane p a g t x)
      (lane p a g t (x+1))=lane p a g (t+1) x := by
  dsimp only [lane,update]
  rw [advanceAxis,advanceScout,advanceStore]

def seed (p : CTS.Program) (base : Bool) : Lane p :=
  ⟨⟨⟨base,false,false⟩,if base then counter 0 0 else through false,false,false⟩,
    ⟨false,begin p,(issue (begin p) false).2,false,(returning p,blank),blank⟩,
    ⟨false,((⟨0,p.positive⟩,false),flush p),false,false,flush p,false⟩⟩

theorem quiet (p : CTS.Program) (q z : Bool) :
    update false q z (seed p false) (seed p false) (seed p false)=seed p false := by
  rfl

theorem outside (q z : Bool) (l c r : Lane p) :
    update false q z l c r=update false false false l c r := rfl

theorem zeroArray : array 0 0=counter 0 0 := by rw [array,if_pos (by decide),row]

theorem initAxis (e : a 0=false) (x : Nat) :
    axis a 0 x=(seed p (decide (x=0))).axis := by
  cases x with
  | zero =>
    rw [axis,east,push,e,stop,lock,zeroArray]
    rfl
  | succ x =>
    rw [axis,east,push,e,stop,lock,virgin]
    rfl

theorem initScout (p : CTS.Program) (e : g 0=false) (a : Signal) (x : Nat) :
    scout p a g 0 x=(seed p false).scout := by
  have h : (array 0 x).digit=false := by
    cases x with
    | zero => rw [zeroArray];rfl
    | succ x => rw [virgin];rfl
  rw [scout,copy,lock,paint,lock,search,pull,west,pull]
  dsimp only
  rw [h]
  cases x <;> rw [east,push,e,front,push] <;> rfl

theorem initStore (p : CTS.Program) (e : g 0=false) (a : Signal) (x : Nat) :
    store p a g 0 x=(seed p false).store := by
  have h : returnAt a g 0=false := by rw [returnAt,west,pull,east,push,e]
  have q : writer p a g 0 x=((⟨0,p.positive⟩,false),flush p) := by
    cases x <;> rw [writer,push] <;> rfl
  have b : paint p a g 0 x=blank := by rw [paint,lock,search,pull]
  have k : write (p:=p) (⟨0,p.positive⟩,false) blank (flush p)=flush p := by
    apply Fin.ext; simp [write,flush,blank]
  rw [store,west,pull,highWire,pull,overflow,check,cache,lock,q,b]
  dsimp only
  rw [k]
  cases x <;> rw [east,push,h] <;> rfl

theorem initial (p : CTS.Program) (e : a 0=false) (h : g 0=false) (x : Nat) :
    lane p a g 0 x=seed p (decide (x=0)) := by
  rw [lane,initAxis (p:=p) e,initScout p h,initStore p h]
  rfl

theorem before (p : CTS.Program) (e : a 0=false) (h : g 0=false) {t x : Nat} (l : t<x) :
    lane p a g t x=seed p false := by
  induction t generalizing x with
  | zero => rw [initial p e h,decide_eq_false (by omega)]
  | succ t ih => rw [←advance,decide_eq_false (by omega),ih (by omega),ih (by omega),
      ih (by omega),quiet]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
