import Rule30.TrackChimeFrostStripCodec

/-! One translation-invariant decoder of radius 17, then one
radius-one product update. The decoder is independent of input size. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Tile (p : CTS.Program) := Grid.Tile p × Holder

theorem finite (p : CTS.Program) : Fabric.Small (Tile p) := by
  letI := Grid.finite p
  infer_instance

def code (p : CTS.Program) (x : Row) : Tile p :=
  let e := here x 0
  let f := here x 32
  let t := !e && f
  (⟨x 0,t,none,(false,false),blankCell p,if t then some (Slate.inject p true false,false) else none⟩,
    if e then some (!f,ready (get x 0)) else none)

theorem readAgree (n : Nat) (b c : Nat → Bool) (e : ∀i,i<n → b i=c i) :
    read n b=read n c := by
  induction n generalizing b c with
  | zero => rfl
  | succ n ih =>
    rw [read,read,e _ (by omega),ih _ (fun j => c (j+1)) (fun _ h => e _ (by omega))]

theorem radius (p : CTS.Program) (x y : Row) (e : ∀i,-17≤i → i≤17 → x i=y i) :
    code p x=code p y := by
  have a (i : Int) (h : i=0 ∨ i=32) : here x i=here y i := by
    rw [here,here,e (i-17) (by omega) (by omega),e (i-16) (by omega) (by omega)]
  have b : get x 0=get y 0 := congrArg decode (readAgree 9 _ _ (fun j l => e _ (by omega) (by omega)))
  rw [code,code]
  simp only [a _ (.inl rfl),a _ (.inr rfl),b,e 0 (by omega) (by omega)]

def decodeAt (p : CTS.Program) (x : Row) (i : Int) := code p (fun j => x (i+j))

theorem decoded (p : CTS.Program) (x : Row) (i : Int) :
    decodeAt p x i=
      let e := here x i
      let f := here x (i+32)
      let t := !e && f
      (⟨x i,t,none,(false,false),blankCell p,if t then some (Slate.inject p true false,false) else none⟩,
        if e then some (!f,ready (get x i)) else none) := by
  have a (j : Int) : here (fun k => x (i+k)) j=here x (i+j) := by
    simp only [here,Int.add_sub_assoc]
  have b : get (fun k => x (i+k)) 0=get x i := by
    refine congrArg decode (readAgree 9 _ _ (fun k _ => ?_))
    exact congrArg x (by omega)
  simp only [decodeAt,code,a,b,Int.add_zero]

variable {p : CTS.Program}

def send (l c r : Tile p) :=
  if l.1.tip then
    let v := (feed r.2 r.1.wires).2
    some (Slate.inject p v.1 v.2,false)
  else Grid.deliver l.1 c.1 r.1

def rule (l c r : Tile p) : Tile p :=
  (⟨localRule l.1.bit c.1.bit r.1.bit,l.1.tip,none,(feed r.2 r.1.wires).2,
    Grid.store l.1 c.1,send l c r⟩,(feed l.2 l.1.wires).1)

def evolve (x : Int → Tile p) : Nat → Int → Tile p
  | 0 => x
  | t+1 => fun i => rule (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))

theorem projected (x : Int → Tile p) (t : Nat) (i : Int) :
    (evolve x t i).1.bit=run (fun j => (x j).1.bit) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolve,rule,run,Rule30.step,ih]

def blank (p : CTS.Program) : Tile p := code p (fun _ => false)

theorem stable (p : CTS.Program) : rule (blank p) (blank p) (blank p)=blank p := rfl

variable (p : CTS.Program) (w : Word)

def seed := decodeAt p (raw p w)
def running := evolve (seed p w)

theorem projection (t : Nat) (i : Int) :
    (running p w t i).1.bit=run (raw p w) t i := by
  rw [running,projected]
  simp only [seed,decoded]

theorem tails (i : Int) (l : i<0 ∨ 2*↑(span p w)+14<i) : seed p w i=blank p := by
  have g : raw p w i=false := by
    simp [raw,show ¬(15≤i ∧ i<2*↑(span p w)+15) by omega]
  have a : here (raw p w) i=false := Bool.eq_false_iff.mpr (by intro e;rw [marker] at e;omega)
  have b : here (raw p w) (i+32)=false := Bool.eq_false_iff.mpr (by intro e;rw [marker] at e;omega)
  rw [seed,decoded]
  simp [a,b,g,blank,code,show ∀j,here (fun _ => false) j=false from fun _ => rfl]

theorem next (t : Nat) (x : Int) :
    running p w (t+1) x=rule (running p w t (x-1)) (running p w t x) (running p w t (x+1)) :=
  rfl

end Rule30.TrackChime.Frost.Strip
