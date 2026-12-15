import Rule30.TwoFiveTandemScan

/-!
Three successive binary debits share one supplied literal. The first
two writes are raw. The third write is active low. They occupy three
consecutive ticks of one right-moving ray. The same four packet
states work for every digit starting at the third.
-/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
open Tandem (take)
set_option Elab.async false

abbrev Stage := Fin 3

def advance (p : Stage) : Stage := if p=0 then 1 else 2
def prefixCode (p : Stage) := [434857,441246,448439][p.val]!
def literal (p : Stage) (d : Bool) := [22123,142360,89853][p.val]!+262144*d.toNat
def clocks (p : Stage) := List.replicate [3,1,5][p.val]! 140453
def codes (p : Stage) (d : Bool) := prefixCode p::literal p d::clocks p
def response (p : Stage) (d : Bool) (s : State) : State :=
  [1,2,3,0,0,4,3,2,2,3,1,3,4,0,0,2,2,2,3,3,0,1,2,4,4,1,1,1,1,1][10*p.val+5*d.toNat+s.val]!

private def plans (p : Stage) (d : Bool) (s : State) : Dense.Steps :=
  [[(8,"33313"),(7,"13333"),(9,"13333"),(10,"13333"),(10,"33313")],
   [(10,"13333"),(8,"33313"),(10,"33133"),(11,"13333"),(12,"13333")],
   [(10,"13333"),(11,"31333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(8,"33331"),(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(9,"31333"),(10,"13333"),(8,"31333"),(8,"13333"),(10,"31333")],
   [(8,"33313"),(7,"13333"),(9,"31333"),(8,"13333"),(8,"13333")],
   [(10,"13333"),(8,"13333"),(6,"13333"),(9,"31333"),(8,"13333")],
   [(10,"13333"),(10,"33331"),(11,"33331"),(10,"13333"),(10,"33133")],
   [(8,"33331"),(8,"31333"),(8,"31333"),(10,"13333"),(10,"33133")],
   [(9,"31333"),(9,"13333"),(10,"13333"),(12,"13333"),(12,"33133")],
   [(10,"33313"),(8,"13333"),(10,"13333")],
   [(11,"13333"),(8,"13333"),(8,"13333")],
   [(8,"13333"),(10,"13333"),(9,"13333")],
   [(8,"13333"),(10,"31333"),(11,"13333")],
   [(11,"31333"),(10,"13333"),(10,"31333")],
   [(10,"33313"),(12,"13333"),(14,"31333")],
   [(11,"13333"),(9,"13333"),(9,"13333")],
   [(8,"13333"),(9,"13333"),(9,"13333")],
   [(8,"13333"),(8,"31333"),(8,"13333")],
   [(11,"31333"),(12,"13333"),(12,"13333")],
   [(11,"33313"),(12,"13333"),(12,"13333"),(14,"33313"),(12,"13333"),(11,"33331"),(11,"33313")],
   [(9,"13333"),(10,"13333"),(12,"31333"),(12,"33133"),(11,"33331"),(11,"33313"),(10,"13333")],
   [(9,"13333"),(10,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
   [(7,"13333"),(10,"31333"),(7,"13333"),(6,"31333"),(9,"31333"),(8,"13333"),(8,"13333")],
   [(12,"31333"),(14,"13333"),(11,"13333"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(11,"33313"),(12,"33331"),(12,"31333"),(12,"33133"),(11,"33331"),(11,"33313"),(10,"13333")],
   [(9,"13333"),(8,"13333"),(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")],
   [(9,"13333"),(9,"33331"),(12,"31333"),(12,"33133"),(11,"33331"),(11,"33313"),(10,"13333")],
   [(7,"13333"),(12,"31333"),(14,"13333"),(12,"13333"),(11,"33331"),(11,"33313"),(10,"13333")],
   [(12,"31333"),(14,"33313"),(16,"13333"),(12,"13333"),(11,"33331"),(11,"33313"),(10,"13333")]][10*p.val+5*d.toNat+s.val]!

def path (p : Stage) (s : State) : String :=
  ["33313","13333","13333","33331","31333","33313","13333","13333","13333","31333","33313","13333","13333","13333","31333"][5*p.val+s.val]!

theorem safe (p : Stage) (d : Bool) : (codes p d).all Dense.safe=true :=
  by decide +revert +kernel

set_option maxHeartbeats 5000000 in
private theorem checked (p : Stage) (d : Bool) (s : State) :
    Five.check (response p d s) (codes p d) (plans p d s) 8 (packet s)=true := by
  decide +revert +kernel

def raw (p : Stage) (d : Bool) : Device where
  tape := codes p d
  action := response p d
  safe := safe p d
  run := fun {_ _ s} h =>
    Five.run_all (qs:=codes p d) (ps:=plans p d s) (s:=response p d s)
      (safe p d) h.base h.data (checked p d s)

def remap (p : Stage) (s : State) : State :=
  if p=0 then [4,1,2,1,0][s.val]! else [4,1,1,0,2][s.val]!
def finish (p : Stage) := if p=2 then Device.skip else Device.map (remap p)
def gate (p : Stage) (d : Bool) := (raw p d).seq (finish p)
def cost (p : Stage) := [15,13,7][p.val]!

theorem duration (p : Stage) (d : Bool) : (gate p d).cost=cost p := by
  rw [gate,Device.cost_seq,finish]
  split
  · subst p;rfl
  rename_i e
  rw [Device.cost_map]
  have a : ∀ v : Stage, v≠2 → (raw v d).cost+10=cost v := by decide +revert +kernel
  exact a p e

def Legal (p : Stage) (b c f : Bool) : Bool :=
  if p=0 then f && (!b || c)
  else if p=1 then if b then !c && f else !(c && f)
  else !(b && c || b && f || c && f)

def label (p : Stage) (b c f : Bool) : State :=
  if p=0 then if b then 3 else if c then 1 else 0
  else if p=1 then if b then 4 else if c then 2 else if f then 1 else 0
  else if b then 4 else if c then 2 else if f then 0 else 1

def result (p : Stage) (d : Bool) (s : State) :=
  if p=2 then response p d s else remap p (response p d s)

theorem apply_gate (p : Stage) (d : Bool) (s : State) : (gate p d).action s=result p d s := by
  rw [gate,Device.apply_seq,finish,result]
  split
  · rfl
  rw [Device.apply_map];rfl

theorem next (p : Stage) (d b c f : Bool) (h : Legal p b c f=true) :
    Legal (advance p) (take d b) (take (d ^^ b) c) (take (d ^^ b ^^ c) f)=true :=
  by decide +revert +kernel

theorem action (p : Stage) (d b c f : Bool) (h : Legal p b c f=true) :
    (gate p d).action (label p b c f)=
      label (advance p) (take d b) (take (d ^^ b) c) (take (d ^^ b ^^ c) f) := by
  rw [apply_gate]
  decide +revert +kernel

def prepared (p : Stage) (s : State) := evolve (join 1 19 (prefixCode p) (packet s)) 13

theorem prep (p : Stage) (b c f : Bool) (h : Legal p b c f=true) :
    let s := label p b c f
    let z := Stride.parse (path p s)
    Stride.elapsed z=13 ∧
    Stride.checkSteps (prepared p s) 8 27 (join 1 19 (prefixCode p) (packet s)) z=true :=
  by decide +revert +kernel

end Rule30.Two.Feedback.Five.Triple
