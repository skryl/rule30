import Rule30.Quad.Rail

/-!
A signed one-beat advance distinguishes two physical launches with
the very same final register. All four punctual payloads have the
same header trace through the last preloading beat. On a miss, a
packet can still depart using the untouched guard and header.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel
open Countdown (edge phase)
open Weighted (chunk chunk_sound)

def nominal (m : Nat) := 32*m+32
def launch (m : Nat) := nominal m + 2

def slot (s : Q) : Nat := if s=1 then 31 else 32
def label : Q → Q
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 2

def dest (s : Option Q) : Q := s.getD 0

/-- Each row gives the number of valid cells followed by the packed data. -/
def packet : Option Q → Nat × Nat
  | some 0 => (57,0x653c3887e38172)
  | some 1 => (37,0x139e4e9572)
  | some 2 => (55,0x337c9087e38172)
  | some 3 => (52,0x9e4e9b7e38172)
  | none => (67,0x7e3887e3887e38172)

def Hits (m b : Nat) (q : Q) : Option Q → Prop
  | some s => b=32*m+slot s ∧ q=label s
  | none => launch m ≤ b

private def payload (s : Q) (i : Nat) :=
  chunk 89 (contact (phase (slot s)) (label s)) (4*i)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem schedule (s : Q) (i : Fin 3) :
    slot s+i.val < 34 →
    27 ≤ (payload s i.val).1 ∧
      agree 27 (payload s i.val).2 (phase (slot s+i.val)) = true :=
  by decide +revert +kernel

private theorem lengths (s : Q) : slot s = 31 ∨ slot s = 32 := by unfold slot;split <;> simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem endState (s : Q) :
    (packet (some s)).1 ≤ (payload s (34-slot s)).1 ∧
    agree (packet (some s)).1 (payload s (34-slot s)).2 (packet (some s)).2 = true ∧
    0 < (payload s (34-slot s)).1 :=
  by decide +revert +kernel

variable {x : Row} {a : Int} {q : Q} {u : List Op} {m : Nat} {c : Option Q}

private theorem Loaded.delay (h : Loaded x a q u) (s : Q)
    (hit : Hits m (beats q u) (finish q u) (some s))
    (i : Nat) (hi : 0 < (payload s i).1) :
    Has (run x (12*(32*m+slot s+i))) (edge a (32*m+slot s+i))
      (payload s i).1 (payload s i).2 := by
  obtain ⟨e,f⟩ := hit
  have z := h.contact
  dsimp only at z
  rw [e,f,Countdown.cycle] at z
  have r := chunk_sound z (4*i) hi
  rw [←run_add,show 12*(32*m+slot s)+3*(4*i) = 12*(32*m+slot s+i) by omega,
    show edge a (32*m+slot s)+↑(3*(4*i))=edge a (32*m+slot s+i) by unfold edge;omega] at r
  exact r

theorem Loaded.depart (h : Loaded x a q u) (hit : Hits m (beats q u) (finish q u) c) :
    Preload.Scheduled x a (launch m) ∧
    Has (run x (12*launch m)) (edge a (launch m)) (packet c).1 (packet c).2 := by
  cases c with
  | none =>
    change launch m ≤ beats q u at hit
    refine ⟨fun i hi => h.trace i (by omega),?_⟩
    have w := (h.trace _ hit).append (h.safe _ hit)
    have p : phase (launch m) = phase 2 := by
      rw [show launch m=32*(m+1)+2 by unfold launch nominal;omega,Countdown.cycle]
    rw [p] at w
    exact w.replace (by decide) (by decide +kernel)
  | some s =>
    have a0 := lengths s
    have eq : launch m = 32*m+34 := by unfold launch nominal;omega
    constructor
    · intro k hk
      by_cases before : k ≤ beats q u
      · exact h.trace k before
      have b : beats q u=32*m+slot s := hit.1
      let i : Fin 3 := ⟨k-beats q u,by omega⟩
      have e : 32*m+slot s+i.val = k := by unfold i;dsimp;omega
      have ok := schedule s i (by omega)
      have w := (h.delay s hit i.val (by omega)).replace ok.1 ok.2
      rw [e] at w
      rw [show phase k = phase (slot s+i.val) by rw [←e,Nat.add_assoc,Countdown.cycle]]
      exact w
    have w := endState s
    have r := (h.delay s hit (34-slot s) w.2.2).replace w.1 w.2.1
    rwa [show 32*m+slot s+(34-slot s)=launch m by omega] at r

end Rule30.Quad
