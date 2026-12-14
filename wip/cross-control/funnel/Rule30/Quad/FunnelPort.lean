import Rule30.Quad.Shuttle

/-!
An outgoing bit returns as a literal selector at the first data
site. If high, the selector guarantees a clear second site, leaving
the third available for the alternate input.
-/
namespace Rule30.Quad.Funnel
open Center Center.Cycle Center.Masks Center.Reverse
open Motion (Left Tape words)
open ReturnMemory (Out outgoing)
open Compact (Suffix)

def controls := 114629038077
def replies := 1326653440
def sensor := words 37 controls replies
def listen (v : Tape) := Motion.code v sensor

theorem high (v : Tape) : listen v 0=true := rfl

def target (s : Bool) :=
  if s then (mask 13 false true) &&& zeroes 13 1 else zeroes 13 0

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sensorValid (s : Bool) :
    outgoing s &&& Motion.scan 13 (target s) sensor = outgoing s :=
  by decide +revert +kernel

variable {x : Row} {j : Int} {v : Tape} {s : Bool}

private theorem both (h : Member x j 13 (target s)) :
    x (j+1)=s ∧ (s=true → x (j+2)=false) := by
  have lo : (word x (j+1) 13).testBit 0=x (j+1) := by
    simpa using word_bit x (j+1) (show 0<13 by decide)
  have mid : (word x (j+1) 13).testBit 1=x (j+2) := by
    rw [show j+2=j+1+↑(1:Nat) by omega]
    exact word_bit _ _ (by decide)
  unfold Member at h
  cases s
  · change (zeroes 13 0).testBit (word x (j+1) 13)=true at h
    rw [zeroes_bit (by decide) (short _ _ _),lo] at h
    simpa using h
  rw [target,if_pos rfl,mask,if_neg (by decide),if_pos rfl] at h
  rw [Nat.testBit_and,Nat.testBit_xor,full_bit,decide_eq_true (short _ _ _),
    zeroes_bit (by decide) (short _ _ _),zeroes_bit (by decide) (short _ _ _),lo,mid] at h
  simpa using h

set_option maxHeartbeats 3000000 in
theorem arrive (h : Left x j (listen v)) (r : Out x j s) :
    Left (run x 37) j v ∧ run x 37 (j+1)=s ∧
    (s=true → run x 37 (j+2)=false) ∧
    ∀ i<37, run x i j=controls.testBit i := by
  have m := Motion.restrict r (sensorValid s)
  obtain ⟨p,w⟩ := h.execute (show 0<13 by decide) m
  obtain ⟨e,f⟩ := both w
  refine ⟨p,e,f,?_⟩
  intro i hi
  have z := Probe.trace h (show 0<13 by decide) m i hi
  simpa only [sensor,words,List.getElem_ofFn] using z

end Rule30.Quad.Funnel
