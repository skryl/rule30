import Rule30.BobbinLogicReturnCyclerRelayHeadWindow

/-! A fixed binary word in the head stream. Sample every possible
start at command phase four. The word consists of d copies of
00100 followed by one high. This is a test on the source, not on
cells of Rule 30. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 13000

def Sees (w : Word) (s : Nat) : Word → Prop
  | [] => True
  | a::u => (line source w s).head?=some a ∧ Sees w (s+1) u

def pattern (d : Nat) := children (ticks 1 d) ++ [true]
def Match (d : Nat) (w : Word) (s : Nat) := phase s=4 ∧ Sees w s (pattern d)

theorem width (d : Nat) : (pattern d).length=5*d+1 := by
  rw [pattern,List.length_append,(copies d).1]
  rfl

theorem motif (d : Nat) :
    pattern (d+1)=[false,false,true,false,false]++pattern d := by
  change children (1::ticks 1 d)++[true]=_
  rw [children,List.flatMap_cons,List.append_assoc]
  rfl

theorem record {w x y : Word} {s : Nat} (h : line source w s=x++y) :
    Sees w s x := by
  induction x generalizing s y with
  | nil => exact True.intro
  | cons a x ih =>
    have g := sweep (x:=[a]) (y:=x++y) h
    rw [List.append_assoc] at g
    exact ⟨by rw [h];rfl,ih g⟩

theorem labels {w x y : Word} {s : Nat} (h : Sees w s (x++y)) :
    log w s x.length=(Fifo.scan (phase s) x).ones ∧ Sees w (s+x.length) y := by
  induction x generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons a x ih =>
    obtain ⟨g,f⟩ := ih h.2
    rw [List.length_cons,show s+(x.length+1)=s+1+x.length by omega]
    refine ⟨?_,f⟩
    rw [log,g,h.1,Fifo.scan,←phase.add]
    cases a <;> rfl

theorem detects {w : Word} {d s : Nat} (h : Match d w s) : Window d w s := by
  obtain ⟨a,g⟩ := labels (x:=children (ticks 1 d)) (y:=[true]) h.2
  have f := Fifo.scan.write s (children (ticks 1 d))
  rw [(copies d).1] at g
  rw [h.1,(copies d).1,(copies d).2.1] at a f
  exact ⟨a,f.symm,g.1⟩

variable {k n : Nat} {b : Bool}

theorem live (h : Hits k n true) (m d N : Nat) :
    ∃s,N≤s ∧ Match d (seed k n m) s := by
  obtain ⟨s,l,q,x,g⟩ := sourcePrefix h m d N
  refine ⟨s,l,q,record (y:=[false,false,false,false]++x) ?_⟩
  rw [g,pattern,List.append_assoc]
  rfl

theorem startsClean (h : Hits k n b) {m s : Nat}
    (g : Match (threshold k) (seed k n m) s) :
    stamp (seed k n m) (launch k)<s+5*threshold k :=
  past h (detects g)

theorem recognizes (h : Hits k n b) (m : Nat) :
    (∃s, Match (threshold k) (seed k n m) s) ↔ b=true := by
  constructor
  · rintro ⟨s,g⟩
    exact (alarm h m).mp ⟨s,detects g⟩
  · intro g
    subst b
    obtain ⟨s,_,a⟩ := live h m (threshold k) 0
    exact ⟨s,a⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
