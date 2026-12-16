import Rule30.TagRelayApexRetryGate
import Rule30.TagRelayApexSustainReceive

/-! The actual message after any pattern of erasures preserves the
head and write observables. Two raw taps additionally distinguish
a completed full erasure from both the initial miss and a clean pass. -/
namespace Rule30.TagRelay.Apex.RetryGate
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Sustain (Faults arriving)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (encode flag after)
set_option maxHeartbeats 6000000

def sample (x : Row) (e : Faults) (n j : Nat) :=
  if j<38 then loop.trial x e (visit*n+16852) (151+↑j) else false
def ticket (q : Nat → Bool) := q 13 && !q 28
def head (q : Nat → Bool) : Word :=
  if !q 0 && q 22 then [] else if ticket q then flag
  else [q 1 && q 28,false,false,false]
def appendant (q : Nat → Bool) : Word :=
  if ticket q then flag++flag else if q 0 && q 2 then flag
  else if q 1 && q 14 then encode [true,false] else []
def waiting (q : Nat → Bool) := q 0 && !q 26
def erased (q : Nat → Bool) := !q 0 && !q 32

variable {x : Row} {i : Nibble}

theorem tables (i : Nibble) (h : i∈Busy.labels) (a : Guardian.Mode) :
    let q := Busy.expected (arriving (code i) a)
    head q=Siren.Source.consumed (Busy.refer i) ∧
    appendant q=Siren.Source.emitted (Busy.refer i) ∧
    (waiting q=true ↔ Busy.refer i=Siren.queued) ∧
    (ticket q=true ↔ Busy.refer i=5) ∧
    (erased q=true ↔ i=5 ∧ a=.blank) := by
  cases a <;> decide +revert +kernel

theorem values (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    sample x e n=Busy.expected (arriving (code (Busy.position i n)) (e n)) := by
  have a := loop.message g e n
  rw [translated h] at a
  funext j
  rw [sample,Busy.expected]
  split
  · have b := a j ‹j<38›
    rw [HiddenTile.Fir.view,Int.zero_add] at b
    exact b.symm
  rfl

theorem read (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    head (sample x e n)=(Busy.current i n).tape.take 4 ∧
    (Busy.current i (n+1)).tape=(Busy.current i n).tape.drop 4 ++ appendant (sample x e n) ∧
    (waiting (sample x e n)=true ↔ (Busy.current i n).tape=encode [false] ++ flag) ∧
    (ticket (sample x e n)=true ↔ Busy.requested i n) ∧
    (erased (sample x e n)=true ↔ Busy.position i n=5 ∧ e n=.blank) := by
  have a := Siren.Source.invariant (Busy.selected h) n
  obtain ⟨u,v,p,d,b⟩ := tables _ (Busy.stays i (Busy.listed h) n) (e n)
  rw [values g h,u,v,p,d,b,Busy.requested,Busy.current,Busy.current,Busy.translated h,
    Siren.stored a,Siren.flag_iff (Busy.selected h),a.front]
  have q : Siren.Source.current (Busy.refer i) (n+1)=
      after (Siren.Source.current (Busy.refer i) n) 4 := by
    rw [Siren.Source.current,Siren.Source.current,Nat.mul_succ,Rotor.Front.Pair.Compass.Siren.add]
  rw [q,a.pop]
  simp

def report (x : Row) (e : Faults) (dense : Bool) (t : Nat) :=
  Loss.Detect.report 9 dense (loop.trial x e) t

theorem exact_time (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (dense : Bool) (t : Nat) :
    report x e dense t ↔ ∃n,t=visit*n+2104 ∧ Busy.position i n=5 ∧ e n≠.blank := by
  rw [report,loop.detected g]
  apply exists_congr
  intro n
  rw [translated h,cost,(labels _ (Busy.stays i (Busy.listed h) n)).2.1]

theorem detected (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (dense : Bool) (t : Nat) :
    report x e dense t ↔ ∃n,t=visit*(n+1)+2104 ∧ Busy.requested i n ∧ e (n+1)≠.blank := by
  rw [exact_time g h]
  constructor
  · rintro ⟨_|n,rfl,b,p⟩
    · have q : ∀j : Nibble,j∈Busy.seeds → j≠5 := by decide +kernel
      exact False.elim (q _ h b)
    exact ⟨n,rfl,(Busy.rearmed h n).mp b,p⟩
  rintro ⟨n,rfl,b,p⟩
  exact ⟨n+1,rfl,(Busy.rearmed h n).mpr b,p⟩

theorem surviving (g : Prepared x Busy.start) (e : Faults) (dense : Bool) (t : Nat) :
    report x e dense t ↔ ∃n,t=visit*n+2104 ∧ 4≤n ∧ e n≠.blank := by
  rw [exact_time g (by decide)]
  simp only [Busy.onset]

theorem physical : ∃enc : Encoding,∀i : Nibble,i∈Busy.seeds → ∀e : Faults,
    (∀n,head (sample (enc.row (Busy.input i)) e n)=(Busy.current i n).tape.take 4 ∧
      (Busy.current i (n+1)).tape=(Busy.current i n).tape.drop 4 ++
        appendant (sample (enc.row (Busy.input i)) e n)) ∧
    (∀dense t,report (enc.row (Busy.input i)) e dense t ↔
        ∃n,t=visit*(n+1)+2104 ∧ Busy.requested i n ∧ e (n+1)≠.blank) := by
  obtain ⟨enc,a⟩ := encoding
  refine ⟨enc,fun i h e => ?_⟩
  have b := a i h
  exact ⟨fun n => ⟨(read b h e n).1,(read b h e n).2.1⟩,detected b h e⟩

theorem halting (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (dense : Bool) :
    (∃t,report x e dense t) ↔
      Siren.Source.halts (Busy.refer i) ∧ ∃n,4≤n ∧ e n≠.blank := by
  rw [Siren.Source.halt_iff (Busy.selected h)]
  have key := (show ∀j : Nibble,Busy.refer j=13 ↔ j=Busy.start by decide +kernel) i
  have a : i≠Busy.start → i∈[Busy.ordinary,Busy.pause,Busy.zero,Busy.empty] :=
    (show ∀j : Nibble,j∈Busy.seeds → j≠Busy.start →
      j∈[Busy.ordinary,Busy.pause,Busy.zero,Busy.empty] by decide +kernel) i h
  by_cases b : i=Busy.start
  · subst i
    simp only [surviving g,show Busy.refer Busy.start=Siren.start by decide +kernel,true_and]
    constructor
    · rintro ⟨_,n,_,w⟩;exact ⟨n,w⟩
    rintro ⟨n,w⟩;exact ⟨_,n,rfl,w⟩
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨n,_,u,_⟩ := (exact_time g h e dense t).mp v
    exact False.elim (Busy.quiet i (a b) n u)
  rintro ⟨v,_⟩
  exact False.elim (b (key.mp v))

end Rule30.TagRelay.Apex.RetryGate
